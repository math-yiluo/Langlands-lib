import Langlands.Endoscopy.Global.AuxiliaryDualFibre
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.Topology.ComplexCharacterExtension

/-! # Generation of the common auxiliary dual group from its two factors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open AuxiliaryFibreProduct AuxiliaryRatio

section Geometry

private theorem joint {S : Scheme} {X U Y Z G : GroupScheme S}
    {p : U ⟶ Y} {q : U ⟶ Z} {f : Y ⟶ G} {h : Z ⟶ G}
    (square : IsPullback p q f h) (g : Over.mk (𝟙 S) ⟶ U.X)
    {x y : X ⟶ U} (h₁ : x ≫ p = y ≫ p)
    (h₂ : x ≫ (U.innerIso g).hom ≫ q = y ≫ (U.innerIso g).hom ≫ q) : x = y := by
  apply square.hom_ext h₁
  rw [innerIso_hom_comp, ← Category.assoc, ← Category.assoc y] at h₂
  exact (cancel_mono _).mp h₂

variable {F : Type} [Field F] {G H Y Z : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "tc" => CommGroupScheme.baseChange (algebraBaseMap F K)

set_option maxHeartbeats 600000 in
private theorem jointLattice {p : H ⟶ Y} {q : H ⟶ Z} {f : Y ⟶ G} {h : Z ⟶ G}
    (square : IsPullback p q f h) (a a' : Choice F H) (b : Choice F Y) (c : Choice F Z)
    (r : a.torus ⟶ b.torus) (s : a'.torus ⟶ c.torus)
    (hr : CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ p)
    (hs : CommGroupScheme.groupHom s ≫ c.inclusion = a'.inclusion ≫ q)
    {g : rationalPoints ((bc).obj H)} {e : (tc).obj a.torus ≅ (tc).obj a'.torus}
    (he : a.IsConjugationComparison K a' g e) {x y : a.lattice K}
    (hx : x ≫ (tc).map r = y ≫ (tc).map r)
    (hy : (x ≫ e.hom) ≫ (tc).map s = (y ≫ e.hom) ≫ (tc).map s) : x = y := by
  have : Mono a.inclusion.hom.hom.left := a.isMaximal.2.1.mono
  have : Mono a.inclusion.hom.hom := Over.mono_of_mono_left _
  have : Mono a.inclusion := (Grp.forget _).mono_of_mono_map (f := a.inclusion) this
  apply Additive.ofMul.injective
  change CommGroupScheme.groupHom x = CommGroupScheme.groupHom y
  apply (cancel_mono ((bc).map a.inclusion)).mp
  apply joint (square.map bc) g
  · have eq : CommGroupScheme.groupHom x ≫ (bc).map (CommGroupScheme.groupHom r) =
        CommGroupScheme.groupHom y ≫ (bc).map (CommGroupScheme.groupHom r) :=
      congrArg CommGroupScheme.groupHom hx
    rw [Category.assoc, Category.assoc (CommGroupScheme.groupHom y), ← Functor.map_comp,
      ← hr, Functor.map_comp, ← Category.assoc, eq, Category.assoc]
  · have eq : (CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom e.hom) ≫
        (bc).map (CommGroupScheme.groupHom s) =
        (CommGroupScheme.groupHom y ≫ CommGroupScheme.groupHom e.hom) ≫
          (bc).map (CommGroupScheme.groupHom s) := congrArg CommGroupScheme.groupHom hy
    unfold Choice.IsConjugationComparison at he
    have hq := congrArg (fun i => i ≫ (bc).map q) he
    rw [Category.assoc, Category.assoc (CommGroupScheme.groupHom e.hom),
      ← Functor.map_comp, ← hs, Functor.map_comp] at hq
    simp only [Category.assoc, hq]
    simpa only [Category.assoc] using congrArg (fun i => i ≫ (bc).map c.inclusion) eq

private def latticeHom (a : Choice F H) (b : Choice F Y) (r : (tc).obj a.torus ⟶ (tc).obj b.torus) :
    Multiplicative (a.lattice K) →* Multiplicative (b.lattice K) :=
  (AddMonoidHom.mk' (fun x : a.lattice K => x ≫ r)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toMultiplicative

private theorem factorDual (a a' : Choice F H) (b : Choice F Y) (c : Choice F Z)
    (r : (tc).obj a.torus ⟶ (tc).obj b.torus) (s : (tc).obj a'.torus ⟶ (tc).obj c.torus)
    (e : (tc).obj a.torus ≅ (tc).obj a'.torus)
    (hinj : ∀ {x y : a.lattice K}, x ≫ r = y ≫ r →
      (x ≫ e.hom) ≫ s = (y ≫ e.hom) ≫ s → x = y) (θ : TorusDualPoints a) :
    ∃ (u : TorusDualPoints b) (v : TorusDualPoints c),
      θ = dualPullback a b r u * dualPullback a a' e.hom (dualPullback a' c s v) := by
  let l := latticeHom a b r
  let m := (latticeHom a' c s).comp (latticeHom a a' e.hom)
  have hi : Function.Injective (l.prod m) := by
    intro x y hxy
    exact toAdd.injective (hinj (x := x.toAdd) (y := y.toAdd)
      (congrArg (fun p => p.1.toAdd) hxy) (congrArg (fun p => p.2.toAdd) hxy))
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension _ hi θ
  refine ⟨χ.comp (MonoidHom.inl _ _), χ.comp (MonoidHom.inr _ _), ?_⟩
  apply MonoidHom.ext
  intro x
  rw [← hχ]
  change χ (l x, m x) = χ (l x, 1) * χ (1, m x)
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

end Geometry

section Tori

variable {F : Type} [Field F] [NumberField F] {G H Y Z : GroupScheme (Spec (CommRingCat.of F))}
  {W : Type} [Group W]
  {L A B : MatrixLGroup (Field.absoluteGaloisGroup F)}
local notation "K" => AlgebraicClosure F

omit [NumberField F] in
private theorem embed_mem (π : W →* Field.absoluteGaloisGroup F) (M : DualModel F H L)
    (a : Choice F H) (u : TorusDualPoints a) :
    (M.embed a u, (1 : W)) ∈ (L.weilPullback π).group := by
  change M.embed a u ∈ (L.weilPullback π).dual
  rw [dual_weilPullback]
  exact (M.isDual a).2.1 ⟨u, rfl⟩

omit [NumberField F] in
private theorem center_mem (M : DualModel F H L) (a : Choice F H)
    {x : ComplexGL L.n} (hx : x ∈ center L) : x ∈ (M.embed a).range := by
  rw [← (M.isDual a).2.2.2.1]
  exact ⟨hx.1, fun _ hy => hx.2 _ ((M.isDual a).2.1 hy)⟩

set_option maxHeartbeats 800000 in
/-- Up to conjugating the second torus, the two images contain the whole centre
in their product. The two choices upstairs can be independent. -/
theorem center_factor {p : H ⟶ Y} {q : H ⟶ Z} {f : Y ⟶ G} {h : Z ⟶ G}
    (square : IsPullback p q f h) (hH : IsConnectedReductive H)
    (π : W →* Field.absoluteGaloisGroup F) (M : DualModel F H L)
    (N : DualModel F Y A) (P : DualModel F Z B)
    (i : (A.weilPullback π).group →* (L.weilPullback π).group)
    (j : (B.weilPullback π).group →* (L.weilPullback π).group)
    (hi : OnTori p M N i) (hj : OnTori q M P j) :
    ∀ x ∈ center (L.weilPullback π),
      ∃ u : (A.weilPullback π).group, u.1.2 = 1 ∧
      ∃ v : (B.weilPullback π).group, v.1.2 = 1 ∧
      ∃ w ∈ (L.weilPullback π).dual, x = (i u).1.1 * (w * (j v).1.1 * w⁻¹) := by
  obtain ⟨a, b, r, hr, hri⟩ := hi
  obtain ⟨a', c, s, hs, hsj⟩ := hj
  obtain ⟨g, e, he⟩ := Choice.exists_isConjugationComparison K hH a a'
  obtain ⟨w, hw, hw'⟩ := (M.compare a a' e).mp ⟨g, he⟩
  rw [center_weilPullback, dual_weilPullback]
  intro x hx
  obtain ⟨θ, rfl⟩ := center_mem M a hx
  obtain ⟨u, v, rfl⟩ := factorDual a a' b c _ _ e (jointLattice square a a' b c r s hr hs he) θ
  refine ⟨⟨_, embed_mem π N b u⟩, rfl, ⟨_, embed_mem π P c v⟩, rfl, w, hw, ?_⟩
  rw [hri, hsj, hw', map_mul]

end Tori

section Group

variable {W : Type} [Group W] {A B J : MatrixLGroup W}

private theorem mem_dual {x : J.group} (hx : x.val.2 = 1) : x.val.1 ∈ J.dual := by
  change (x.val.1, (1 : W)) ∈ J.group
  rw [← hx]
  exact x.property

private theorem conj_center {w v a b c d : ComplexGL J.n}
    (hv : v ∈ J.dual) (hc : c ∈ center J) (hd : d ∈ center J)
    (ha : a ∈ J.dual) (hb : b ∈ J.dual) (ew : w = c * a) (ev : v = d * b) :
    w * v * w⁻¹ = a * b * a⁻¹ * d := by
  have eq : w * v * w⁻¹ = a * v * a⁻¹ := by
    rw [ew, ← hc.2 _ ha, mul_inv_rev, mul_assoc a c, ← hc.2 _ hv]
    group
  rw [eq, ev, ← hd.2 _ hb]
  have h := hd.2 _ (J.dual.inv_mem ha)
  rw [mul_assoc a (b * d), mul_assoc b d, ← h]
  group

set_option maxHeartbeats 450000 in
private theorem generate_aux_of_factor {n : ℕ} {E : Subgroup (ComplexGL n × W)}
    (f : E →* A.group) (g : E →* B.group) (i : A.group →* J.group) (j : B.group →* J.group)
    (pf : ∀ x, (f x).1.2 = x.1.2) (pg : ∀ x, (g x).1.2 = x.1.2)
    (pi : ∀ x, (i x).1.2 = x.1.2) (pj : ∀ x, (j x).1.2 = x.1.2)
    (agree : ∀ x : E, x.1.2 = 1 → i (f x) = j (g x))
    (generate : ∀ z ∈ J.dual, ∃ t ∈ center J, ∃ h : E, h.1.2 = 1 ∧ z = t * (i (f h)).1.1)
    (factor : ∀ x ∈ center J, ∃ u : A.group, u.1.2 = 1 ∧ ∃ v : B.group, v.1.2 = 1 ∧
      ∃ w ∈ J.dual, x = (i u).1.1 * (w * (j v).1.1 * w⁻¹)) :
    ∀ z ∈ J.dual, ∃ u : A.group, u.1.2 = 1 ∧
      ∃ v : B.group, v.1.2 = 1 ∧ (j v).1.1 ∈ center J ∧ z = (i u).1.1 * (j v).1.1 := by
  have him (x : E) (hx : x.1.2 = 1) : (i (f x)).1.1 ∈ J.dual :=
    mem_dual (x := i (f x)) (by rw [pi, pf, hx])
  intro z hz
  obtain ⟨t, ht, h, hh, rfl⟩ := generate z hz
  obtain ⟨u, hu, v, hv, w, hw, et⟩ := factor t ht
  have hv' : (j v).1.1 ∈ J.dual := mem_dual (x := j v) (by rw [pj, hv])
  obtain ⟨c, hc, k, hk, ew⟩ := generate w hw
  obtain ⟨d, hd, m, hm, ev⟩ := generate _ hv'
  have he := conj_center hv' hc hd (him k hk) (him m hm) ew ev
  have ed : (j (v * (g m)⁻¹)).1.1 = d := by
    rw [map_mul, map_inv, ← agree m hm]
    change (j v).1.1 * (i (f m)).1.1⁻¹ = d
    rw [ev, mul_inv_cancel_right]
  refine ⟨f h * u * (f k * f m * (f k)⁻¹), ?_, v * (g m)⁻¹, ?_, ed.symm ▸ hd, ?_⟩
  · change (f h).1.2 * u.1.2 * ((f k).1.2 * (f m).1.2 * (f k).1.2⁻¹) = 1
    simp only [pf, hh, hu, hk, hm, inv_one, one_mul]
  · change v.1.2 * (g m).1.2⁻¹ = 1
    rw [pg, hm, hv, inv_one, one_mul]
  · rw [← ht.2 _ (him h hh), et, he, ed, map_mul, map_mul, map_mul, map_mul, map_inv]
    change _ = (i (f h)).1.1 * (i u).1.1 * ((i (f k)).1.1 * (i (f m)).1.1 * (i (f k)).1.1⁻¹) * d
    simp only [mul_assoc]

end Group

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}
  {R : Realization D} {z t : ZExtension R.group.G}

/-- Construct compatible lifts from torus compatibility on the projections,
agreement on the old dual group and generation by that group and the centre. -/
def compatibleOfOnTori (A : Lift R z) (B : Lift R t)
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)} (M : DualModel F (fibre z t).H L)
    (i : (A.L.weilPullback S.projection.toMonoidHom).group →*
      (L.weilPullback S.projection.toMonoidHom).group)
    (j : (B.L.weilPullback S.projection.toMonoidHom).group →*
      (L.weilPullback S.projection.toMonoidHom).group)
    (hi : OnTori (left z t) M A.model i) (hj : OnTori (right z t) M B.model j)
    (ci : Continuous i) (cj : Continuous j)
    (pi : ∀ x, (i x).1.2 = x.1.2) (pj : ∀ x, (j x).1.2 = x.1.2)
    (ii : Function.Injective i) (ij : Function.Injective j)
    (agree : ∀ x : D.datum.group, x.1.2 = 1 → i (A.embedding x) = j (B.embedding x))
    (generate : ∀ x ∈ (L.weilPullback S.projection.toMonoidHom).dual,
      ∃ c ∈ center (L.weilPullback S.projection.toMonoidHom), ∃ h : D.datum.group,
        h.1.2 = 1 ∧ x = c * (i (A.embedding h)).1.1) :
    CompatibleLifts A.embedding B.embedding (L.weilPullback S.projection.toMonoidHom) where
  left := i
  right := j
  left_continuous := ci
  right_continuous := cj
  left_over := pi
  right_over := pj
  left_injective := ii
  right_injective := ij
  agree := agree
  generate := generate
  generate_aux := generate_aux_of_factor A.embedding B.embedding i j A.lies_over B.lies_over
    pi pj agree generate (center_factor (isPullback z t) (fibre z t).isZExtension.source_reductive
      S.projection.toMonoidHom M A.model B.model i j hi hj)

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
