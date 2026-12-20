import Langlands.Endoscopy.CoTempered.SummandPair
import Langlands.Endoscopy.CoTempered.LocalHalvingProof
import Langlands.Endoscopy.CoTempered.IntertwiningAubertProof
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Representation.Smooth.Transfer.SubquotientProof
import Mathlib.LinearAlgebra.Projection

/-! # Matching the two summands of a maximal induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a h

namespace SummandPair

section Projection
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (P : TwoSummands ρ)

private theorem complementary (i : Bool) :
    IsCompl (P.part i).toSubmodule (P.part (!i)).toSubmodule := by
  cases i
  · exact P.compl
  · exact P.compl.symm

private theorem decompose (i : Bool) (v : V) :
    ∃ x ∈ (P.part i).toSubmodule, ∃ y ∈ (P.part (!i)).toSubmodule, x + y = v := by
  apply Submodule.mem_sup.mp
  rw [(complementary P i).sup_eq_top]
  exact Submodule.mem_top

/-- Equivariance follows by decomposing a vector along the two invariant subspaces. -/
private def retractPart (i : Bool) : ρ.IntertwiningMap (P.part i).toRepresentation where
  toLinearMap := (P.part i).toSubmodule.projectionOnto _ (complementary P i)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, hx, y, hy, rfl⟩ := decompose P i v
    apply Subtype.ext
    let E := (P.part i).toSubmodule.projection _ (complementary P i)
    change E (ρ g (x + y)) = ρ g (E (x + y))
    rw [map_add, map_add, map_add E,
      Submodule.projection_apply_of_mem_left _ ((P.part i).apply_mem_toSubmodule g hx),
      Submodule.projection_apply_of_mem_right _ ((P.part (!i)).apply_mem_toSubmodule g hy),
      Submodule.projection_apply_of_mem_left _ hx, Submodule.projection_apply_of_mem_right _ hy,
      add_zero, add_zero]

private def proj (i : Bool) : ρ.IntertwiningMap ρ := (P.incl i).comp (retractPart P i)

private theorem proj_left (i : Bool) {x : V} (hx : x ∈ (P.part i).toSubmodule) :
    proj P i x = x := Submodule.projection_apply_of_mem_left (complementary P i) hx

private theorem proj_right (i : Bool) {x : V} (hx : x ∈ (P.part (!i)).toSubmodule) :
    proj P i x = 0 := Submodule.projection_apply_of_mem_right (complementary P i) hx

private theorem proj_idem (i : Bool) (x : V) : proj P i (proj P i x) = proj P i x :=
  proj_left P i (retractPart P i x).property

private theorem proj_ne (i : Bool) : proj P i ≠ proj P (!i) := by
  obtain ⟨v, hv, hne⟩ := P.nonzero i
  intro he
  have hh : v ∈ (P.part (!(!i))).toSubmodule := by simpa
  exact hne ((proj_left P i hv).symm.trans ((DFunLike.congr_fun he v).trans (proj_right P _ hh)))

private def swap (Q : TwoSummands ρ) : TwoSummands ρ where
  part i := Q.part (!i)
  compl := Q.compl.symm
  nonzero i := Q.nonzero (!i)

end Projection

/-- The splitting of a given idempotent is unique up to an isomorphism over the ambient object. -/
private theorem identify {C : Type*} [Category C] {X Y Z : C}
    (a : X ⟶ Z) (b : Z ⟶ X) (c : Y ⟶ Z) (d : Z ⟶ Y)
    (hab : a ≫ b = 𝟙 X) (hcd : c ≫ d = 𝟙 Y) (he : b ≫ a = d ≫ c) :
    ∃ e : X ≅ Y, a = e.hom ≫ c := by
  have ha : (a ≫ d) ≫ c = a := by rw [Category.assoc, ← he, ← Category.assoc, hab, Category.id_comp]
  have hc : (c ≫ b) ≫ a = c := by rw [Category.assoc, he, ← Category.assoc, hcd, Category.id_comp]
  refine ⟨⟨a ≫ d, c ≫ b, ?_, ?_⟩, ha.symm⟩
  · rw [← Category.assoc, ha, hab]
  · rw [← Category.assoc, hc, hcd]

private theorem dualIdentify {C : Type*} [Category C] (D : C ⥤ C) {X Y U V : C}
    (e : D.obj U ≅ V) (a : X ⟶ U) (b : U ⟶ X) (c : Y ⟶ V) (d : V ⟶ Y)
    (hab : a ≫ b = 𝟙 X) (hcd : c ≫ d = 𝟙 Y) (he : dualMap D e e (b ≫ a) = d ≫ c) :
    ∃ k : D.obj X ≅ Y, D.map a ≫ e.hom = k.hom ≫ c := by
  refine identify (D.map a ≫ e.hom) (e.inv ≫ D.map b) c d ?_ hcd ?_
  · simp [← D.map_comp, hab]
  · simpa [dualMap] using he

section Restriction
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {H : Type h} [Group H] [TopologicalSpace H]
    (C : ObjectProperty (SmoothRep.{0,h,r} ℂ H)) (j : H →* G)
    (hs : IsSmooth (ρ.comp j)) (hc : C (SmoothRep.of _ hs)) (P : TwoSummands ρ)

include hs in
private theorem smoothPart (i : Bool) : IsSmooth ((P.part i).toRepresentation.comp j) := by
  exact isSmooth_of_injective (σ := ρ.comp j)
    ⟨(P.incl i).toLinearMap, fun g => (P.incl i).isIntertwining' (j g)⟩ Subtype.val_injective hs

include hc in
private theorem memPart (stable : C.IsStableUnderRetracts) (i : Bool) :
    C (SmoothRep.of _ (smoothPart j hs P i)) := by
  refine C.prop_of_retract ?_ hc
  refine ⟨SmoothRep.ofHom ⟨(P.incl i).toLinearMap, fun g => (P.incl i).isIntertwining' (j g)⟩,
    SmoothRep.ofHom ⟨(retractPart P i).toLinearMap,
      fun g => (retractPart P i).isIntertwining' (j g)⟩,
    ?_⟩
  rw [← SmoothRep.ofHom_hom (_ ≫ _), ← SmoothRep.ofHom_hom (𝟙 _)]
  congr 1
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact Submodule.projectionOnto_apply_left (complementary P i) x

private abbrev res (f : ρ.IntertwiningMap ρ) := restrictHom C j hs hc hs hc f

private theorem res_comp (f g : ρ.IntertwiningMap ρ) :
    res C j hs hc (g.comp f) = res C j hs hc f ≫ res C j hs hc g := rfl

private theorem res_injective : Function.Injective (res C j hs hc) := by
  intro f g he
  apply Representation.IntertwiningMap.ext
  exact congrArg (fun k => (SmoothRep.hom k.hom).toLinearMap) he

end Restriction

section Match
variable {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ T) (P : TwoSummands ρ) (Q : TwoSummands σ)

private abbrev image (f : σ.IntertwiningMap σ) := dualMap M.D M.ι M.ι
  (res M.Q M.restrict M.temperedSmooth M.temperedMem f)

private theorem matched (stable : M.Q.IsStableUnderRetracts)
    (he : ∀ i, image M (proj Q i) = res M.Q M.restrict M.smooth M.mem (proj P i)) :
    Nonempty (M.Matched P Q) := by
  let hp := smoothPart M.restrict M.smooth P
  let hq := smoothPart M.restrict M.temperedSmooth Q
  let cp := memPart M.Q M.restrict M.smooth M.mem P stable
  let cq := memPart M.Q M.restrict M.temperedSmooth M.temperedMem Q stable
  have h (i : Bool) : ∃ e : M.D.obj (restrictObj M.Q M.restrict (Q.part i).toRepresentation
      (hq i) (cq i)) ≅ restrictObj M.Q M.restrict (P.part i).toRepresentation (hp i) (cp i),
      M.D.map (restrictHom M.Q M.restrict (hq i) (cq i) M.temperedSmooth M.temperedMem
        (Q.incl i)) ≫ M.ι.hom = e.hom ≫
          restrictHom M.Q M.restrict (hp i) (cp i) M.smooth M.mem (P.incl i) := by
    refine dualIdentify M.D M.ι _
      (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem (hq i) (cq i) (retractPart Q i)) _
      (restrictHom M.Q M.restrict M.smooth M.mem (hp i) (cp i) (retractPart P i)) ?_ ?_ (he i)
    · exact smoothHom_ext (LinearMap.ext fun x => Submodule.projectionOnto_apply_left
        (complementary Q i) x)
    · exact smoothHom_ext (LinearMap.ext fun x => Submodule.projectionOnto_apply_left
        (complementary P i) x)
  choose e he' using h
  exact ⟨⟨hp, cp, hq, cq, e, he'⟩⟩

private theorem image_injective : Function.Injective (image M) := by
  intro f g he
  apply res_injective M.Q M.restrict M.temperedSmooth M.temperedMem
  apply M.D.map_injective
  simpa [image, dualMap] using congrArg (fun k => M.ι.hom ≫ k ≫ M.ι.inv) he

private theorem image_zero : image M 0 = 0 := by
  change dualMap M.D M.ι M.ι 0 = 0
  simp [dualMap]

private theorem image_one : image M 1 = 𝟙 _ := by
  change dualMap M.D M.ι M.ι (𝟙 _) = 𝟙 _
  simp [dualMap]

/-- Lift the transported projection to the full group. The summands may become
reducible on restriction. -/
private theorem transported (hf : M.FullEndomorphisms) (i : Bool) :
    ∃ k : ρ.IntertwiningMap ρ,
      image M (proj Q i) = res M.Q M.restrict M.smooth M.mem k ∧
      (∀ v, k (k v) = k v) ∧ k ≠ 0 ∧ k ≠ 1 := by
  obtain ⟨k, hk⟩ := hf.2 (proj Q i)
  change image M (proj Q i) = res M.Q M.restrict M.smooth M.mem k at hk
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · have hs : (proj Q i).comp (proj Q i) = proj Q i :=
      Representation.IntertwiningMap.ext (LinearMap.ext (proj_idem Q i))
    have ht : image M (proj Q i) ≫ image M (proj Q i) = image M (proj Q i) := by
      unfold image
      rw [← dualMap_comp, ← res_comp, hs]
    rw [hk, ← res_comp] at ht
    have he : k.comp k = k := res_injective M.Q M.restrict M.smooth M.mem ht
    exact DFunLike.congr_fun he
  · rintro rfl
    have he : proj Q i = 0 := image_injective M (hk.trans (image_zero M).symm)
    obtain ⟨x, hx, hne⟩ := Q.nonzero i
    exact hne ((proj_left Q i hx).symm.trans (DFunLike.congr_fun he x))
  · rintro rfl
    have he : proj Q i = 1 := image_injective M (hk.trans (image_one M).symm)
    obtain ⟨x, hx, hne⟩ := Q.nonzero (!i)
    exact hne ((DFunLike.congr_fun he x).symm.trans (proj_right Q i hx))

/-- Once the nontrivial idempotents are known, the two images determine an order. -/
private theorem orient (hf : M.FullEndomorphisms)
    (classify : ∀ k : ρ.IntertwiningMap ρ, (∀ v, k (k v) = k v) → k ≠ 0 → k ≠ 1 →
      k = proj P false ∨ k = proj P true) :
    Nonempty (M.Matched P Q) ∨ Nonempty (M.Matched P (swap Q)) := by
  have hor (i : Bool) : image M (proj Q i) = res M.Q M.restrict M.smooth M.mem (proj P false) ∨
      image M (proj Q i) = res M.Q M.restrict M.smooth M.mem (proj P true) := by
    obtain ⟨k, hk, hid, hn, hu⟩ := transported M Q hf i
    rw [hk]
    exact (classify k hid hn hu).imp (congrArg _) (congrArg _)
  have hne := (image_injective M).ne (proj_ne Q false)
  rcases hor false with h₀ | h₀ <;> rcases hor true with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · exact Or.inl (matched M P Q hf.1 (by rintro (_ | _) <;> assumption))
  · exact Or.inr (matched M P (swap Q) hf.1 (by rintro (_ | _) <;> assumption))
  · exact (hne (h₀.trans h₁.symm)).elim

end Match

section Labels
variable {L : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] {lab : J → LocalGroup.Irr.{g,r} L}
    (S : Summands ρ (fun j => (L.model (lab j)).representation))

private theorem simple (c : LocalGroup.Irr.{g,r} L) : (L.model c).representation.IsIrreducible :=
  c.val.exists_eq.choose_spec.choose

private theorem nontrivialModel (c : LocalGroup.Irr.{g,r} L) : Nontrivial (L.model c) := by
  let := simple c
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (L.model c).representation.asModule

private theorem distinct {c d : LocalGroup.Irr.{g,r} L} (hne : c ≠ d)
    (f : (L.model c).representation.IntertwiningMap (L.model d).representation) : f = 0 := by
  obtain ⟨hc, ec⟩ := c.val.exists_eq.choose_spec
  obtain ⟨hd, ed⟩ := d.val.exists_eq.choose_spec
  have : (L.model c).representation.IsIrreducible := hc
  have : (L.model d).representation.IsIrreducible := hd
  refine (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_left fun hf => hne ?_
  exact Subtype.ext (ec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv hc hd (f.ofBijective hf)).trans ed))

private theorem nonzeroRange (b : J) : ∃ x ∈ LinearMap.range (S.inc b).toLinearMap, x ≠ 0 := by
  let := nontrivialModel (lab b)
  obtain ⟨v, hv⟩ := exists_ne (0 : L.model (lab b))
  refine ⟨S.inc b v, ⟨v, rfl⟩, fun he => hv ?_⟩
  rw [← S.retract b v, he, map_zero]

include S in
/-- A simple summand must occur in every other splitting into simple representations. -/
private theorem occurs (b : J) {I : Type*} [Fintype I] {m : I → LocalGroup.Irr.{g,r} L}
    (T : Summands ρ (fun j => (L.model (m j)).representation)) : ∃ j, lab b = m j := by
  by_contra! h
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := nonzeroRange S b
  change S.inc b v ≠ 0 at hv
  apply hv
  rw [← T.total (S.inc b v)]
  apply Finset.sum_eq_zero
  intro j _
  have hz := distinct (h j) ((T.proj j).comp (S.inc b))
  exact (congrArg (T.inc j) (DFunLike.congr_fun hz v)).trans (map_zero _)

/-- In a multiplicity-free splitting every idempotent is zero or the identity on each part. -/
private theorem idempotentOnRange (inj : Function.Injective lab)
    (k : ρ.IntertwiningMap ρ) (hid : ∀ v, k (k v) = k v) (b : J) :
    (∀ v ∈ LinearMap.range (S.inc b).toLinearMap, k v = 0) ∨
    (∀ v ∈ LinearMap.range (S.inc b).toLinearMap, k v = v) := by
  let f := k.comp (S.inc b)
  let := simple (lab b)
  rcases Representation.IsIrreducible.injective_or_eq_zero f with hf | hf
  · right
    rintro _ ⟨v, rfl⟩
    have he := S.total (f v)
    rw [Finset.sum_eq_single b] at he
    · have eq : S.proj b (f v) = v := by
        apply hf
        change k (S.inc b (S.proj b (f v))) = f v
        rw [he]
        exact hid _
      rw [eq] at he
      exact he.symm
    · intro j _ hj
      have hz := distinct (inj.ne hj.symm) ((S.proj j).comp f)
      exact (congrArg (S.inc j) (DFunLike.congr_fun hz v)).trans (map_zero _)
    · simp
  · left
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hf v

private theorem onParts (P : TwoSummands ρ) (k k' : ρ.IntertwiningMap ρ)
    (h₀ : ∀ x ∈ (P.part false).toSubmodule, k x = k' x)
    (h₁ : ∀ y ∈ (P.part true).toSubmodule, k y = k' y) : k = k' := by
  apply DFunLike.ext
  intro v
  obtain ⟨x, hx, y, hy, rfl⟩ := decompose P false v
  rw [map_add, map_add, h₀ x hx, h₁ y hy]

private theorem classifyIdempotent (inj : Function.Injective lab) (P : TwoSummands ρ) (b b' : J)
    (h₀ : (P.part false).toSubmodule = LinearMap.range (S.inc b).toLinearMap)
    (h₁ : (P.part true).toSubmodule = LinearMap.range (S.inc b').toLinearMap)
    (k : ρ.IntertwiningMap ρ) (hid : ∀ v, k (k v) = k v) (hn : k ≠ 0) (hu : k ≠ 1) :
    k = proj P false ∨ k = proj P true := by
  have t₀ := idempotentOnRange S inj k hid b
  have t₁ := idempotentOnRange S inj k hid b'
  rw [← h₀] at t₀
  rw [← h₁] at t₁
  rcases t₀ with u₀ | u₀ <;> rcases t₁ with u₁ | u₁
  · exact (hn (onParts P k 0 u₀ u₁)).elim
  · right
    exact onParts P k _ (fun x hx => (u₀ x hx).trans (proj_right P true hx).symm)
      (fun y hy => (u₁ y hy).trans (proj_left P true hy).symm)
  · left
    exact onParts P k _ (fun x hx => (u₀ x hx).trans (proj_left P false hx).symm)
      (fun y hy => (u₁ y hy).trans (proj_right P false hy).symm)
  · exact (hu (onParts P k 1 u₀ u₁)).elim

end Labels

section Ranges
variable {L : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] {lab : J → LocalGroup.Irr.{g,r} L}
    (S : Summands ρ (fun j => (L.model (lab j)).representation))

private theorem twoRanges {b b' : J} (hn : b ≠ b') (exhaust : ∀ j, j = b ∨ j = b') :
    ∃ P : TwoSummands ρ,
      (P.part false).toSubmodule = LinearMap.range (S.inc b).toLinearMap ∧
      (P.part true).toSubmodule = LinearMap.range (S.inc b').toLinearMap := by
  have hc : IsCompl (LinearMap.range (S.inc b).toLinearMap)
      (LinearMap.range (S.inc b').toLinearMap) := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro x ⟨v, hv⟩ ⟨w, hw⟩
      change S.inc b v = x at hv
      change S.inc b' w = x at hw
      have hv0 : v = 0 := (S.retract b v).symm.trans
        ((congrArg (S.proj b) (hv.trans hw.symm)).trans (S.orthogonal b b' hn w))
      rw [← hv, hv0, map_zero]
    · rw [codisjoint_iff_le_sup]
      intro v _
      have hu : (Finset.univ : Finset J) = {b, b'} := by
        ext j
        simp [exhaust j]
      have ht := S.total v
      rw [hu, Finset.sum_pair hn] at ht
      exact Submodule.mem_sup.mpr ⟨_, ⟨S.proj b v, rfl⟩, _, ⟨S.proj b' v, rfl⟩, ht⟩
  refine ⟨⟨fun j => (S.inc (if j then b' else b)).range, hc, ?_⟩, rfl, rfl⟩
  exact fun j => nonzeroRange S _

private def pull {G H : Type*} [Group G] [Group H] {τ : Representation ℂ H V}
    (e : G →* H) (P : TwoSummands τ) : TwoSummands (τ.comp e) where
  part i := ⟨(P.part i).toSubmodule, fun g => (P.part i).apply_mem_toSubmodule (e g)⟩
  compl := P.compl
  nonzero := P.nonzero

end Ranges

private theorem noThird {J : Type*} (z : J → ℂ) (hz : ∀ j, z j = 1 ∨ z j = -1)
    (opp : ∀ {j k}, j ≠ k → z k = -z j) {b b' : J} (hn : b ≠ b') (j : J) : j = b ∨ j = b' := by
  by_cases h : j = b
  · exact Or.inl h
  right
  by_contra h'
  have he := opp (Ne.symm h')
  rw [opp hn, neg_neg] at he
  have eq := he.symm.trans (opp (Ne.symm h))
  rcases hz b with hb | hb <;> rw [hb] at eq <;> norm_num at eq

private theorem injectiveLabels {M G A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {L : PairedPacket M A} {P : PairedPacket G C} (N : InductionData L P)
    (hm : P.MultiplicityFree) : N.MultiplicityFree := by
  rintro _ ⟨d, rfl⟩ b b' he
  have eq : N.matchOcc ⟨d, b⟩ = N.matchOcc ⟨d, b'⟩ := hm
    ((N.preserves ⟨d, b⟩).trans (he.trans (N.preserves ⟨d, b'⟩).symm))
  exact eq_of_heq (Sigma.mk.inj (N.matchOcc.injective eq)).2

section Packet
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N) (ht : p.t = 1) (hp : B.Paired x)
    (hi : Function.Injective (B.packet x).pairing) (hr : R.Realizes p N)

include ht hp hi hr in
private theorem ranges (c : p.Class) (b b' : N.Summand c.val) (hne : b ≠ b') :
    (∀ j : N.Summand c.val, j = b ∨ j = b') ∧
    ∃ P : TwoSummands (R.ind p c),
      (P.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
      (P.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap := by
  have h : ∀ j : N.Summand c.val, j = b ∨ j = b' := by
    rcases c with ⟨_, d, rfl⟩
    exact noThird (fun j => B.sign x (N.matchOcc ⟨d, j⟩) (p.component p.flipAll))
      (fun _ => hp.2 _ _) (oppositeReflectionSigns R p N ht hp hi hr d) hne
  exact ⟨h, twoRanges (L := B.group x) (ρ := R.ind p c) (lab := N.label c.val) (S c) hne h⟩

private theorem finiteAction (norm : PacketCoordinates.Normalized R p) :
    FiniteAction.{u,v,w,i,g,r,o,a,i} R p := by
  refine ⟨p.Normalizer, inferInstance, inferInstance, p.word, fun c => ?_⟩
  exact PacketTable.Transfers.Operators.multiplicativeAction R p c (norm c).1
    (norm c).2.1 (norm c).2.2

set_option maxHeartbeats 1400000 in
include ht hp hi hr in
private theorem tempered (norm : PacketCoordinates.Normalized R p)
    {y : Key K} (e : (B.group y).X ≃ₜ* (B.group x).X)
    (d : (B.packet p.residual).Occ) (b b' : N.Summand ((B.packet p.residual).label d))
    (hne : b ≠ b') :
    let c := (B.packet p.residual).toSupport d
    ∃ Q : TwoSummands ((R.ind p c).comp e.toMonoidHom),
      TemperedSplitting.{u,v,w,i,g,r,o,a,i} R (x := y) (y := x) e p d Q ∧
      (Q.part false).toSubmodule = LinearMap.range ((S c).inc b).toLinearMap ∧
      (Q.part true).toSubmodule = LinearMap.range ((S c).inc b').toLinearMap := by
  refine (ranges R p N S ht hp hi hr ((B.packet p.residual).toSupport d) b b' hne).2.elim ?_
  intro P hranges
  refine ⟨pull e.toMonoidHom P, ?_, hranges⟩
  refine ⟨ht, finiteAction R p norm, N, S, (fun i => if i then b' else b), hr, hne, ?_⟩
  rintro (_ | _)
  · exact hranges.1
  · exact hranges.2

private theorem swapTempered {y : Key K} (e : (B.group y).X ≃ₜ* (B.group x).X)
    (d : (B.packet p.residual).Occ)
    (Q : TwoSummands ((R.ind p ((B.packet p.residual).toSupport d)).comp e.toMonoidHom))
    (hQ : TemperedSplitting.{u,v,w,i,g,r,o,a,i} R (x := y) (y := x) e p d Q) :
    TemperedSplitting.{u,v,w,i,g,r,o,a,i} R (x := y) (y := x) e p d (swap Q) := by
  obtain ⟨ht, ha, Nt, St, j, hr, hn, hj⟩ := hQ
  exact ⟨ht, ha, Nt, St, (fun i => j (!i)), hr, hn.symm, fun i => hj (!i)⟩

set_option maxHeartbeats 2400000 in
include ht hp hi hr in
private theorem paired (hm : (B.packet x).MultiplicityFree) (s : B.Swap x)
    (hp' : B.Paired s.original) (hi' : Function.Injective (B.packet s.original).pairing)
    (comp : InductionComparisons.{u,v,w,i,g,r,o,a,h} R p s) :
    PairedInductions.{u,v,w,i,g,r,o,a,h,i} R p N S s := by
  intro c b b' hne
  refine (ranges R p N S ht hp hi hr c b b' hne).2.elim ?_
  intro P hP
  refine ⟨P, hP.1, hP.2, ?_⟩
  refine (comp c).elim fun e h => h.elim fun q h => h.elim fun d h => h.elim fun Nt h => ?_
  have inj := injectiveLabels N hm c.val c.property
  -- Detect two different tempered indices in the auxiliary splitting.
  refine h.2.2.2.1.elim fun m u => u.elim fun U => ?_
  refine (occurs (L := B.group x) (ρ := R.ind p c) (lab := N.label c.val)
    (S c) b (m := m) U).elim fun j hj => ?_
  refine (occurs (L := B.group x) (ρ := R.ind p c) (lab := N.label c.val)
    (S c) b' (m := m) U).elim fun j' hj' => ?_
  have hneq : j ≠ j' := fun he => hne (inj (hj.trans ((congrArg m he).trans hj'.symm)))
  -- Use the realized splitting at the original parameter for the actual ranges.
  refine h.2.2.1.1.elim fun St => ?_
  refine (tempered R q Nt St h.1 hp' hi' h.2.2.1 h.2.1 (y := x) e d j j' hneq).elim fun Q hQ => ?_
  have hclass := classifyIdempotent (L := B.group x) (ρ := R.ind p c) (lab := N.label c.val)
    (S c) inj P b b' hP.1 hP.2
  -- Fix the co-tempered order and orient only the pulled-back pair.
  refine h.2.2.2.2.elim fun M hm' => ?_
  exact (orient M P Q hm'.1 hclass).elim
    (fun hmatch => ⟨e, q, d, Q, hQ.1, M, hmatch, hm'.2⟩)
    (fun hmatch => ⟨e, q, d, swap Q, swapTempered R q (y := x) e d Q hQ.1, M, hmatch, hm'.2⟩)

end Packet
end SummandPair

/-- The marked pair exhausts the splitting, with finite action after pullback and
compatible inclusions for the comparison of the two whole inductions. -/
theorem summandPair : SummandPairStatement.{u,v,w,i,g,r,o,a,h} := by
  intro W _ _ K B D R x p N S ht hp hi hr
  exact ⟨SummandPair.ranges R p N S ht hp hi hr,
    SummandPair.tempered R p N S ht hp hi hr,
    SummandPair.paired R p N S ht hp hi hr⟩

end Langlands.Endoscopy.CoTempered
