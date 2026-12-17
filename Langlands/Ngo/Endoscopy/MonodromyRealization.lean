import Langlands.Ngo.Endoscopy.MonodromyComparison
import Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionRealization
import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # Discrete torsors from transition functions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.FiniteEtale

universe u v

namespace Langlands.Ngo.EtaleRightTorsor.Monodromy

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {D : Type v} [Group D] {T S R U : Over X}

/-- Pull a locally constant function back along a slice morphism. -/
abbrev readAt {A : Type v} (d : LocallyConstant T.left A) (i : S ⟶ T) :=
  d.comap i.left.base.hom

theorem readAt_comp {A : Type v} (d : LocallyConstant T.left A) (i : S ⟶ T) (j : R ⟶ S) :
    readAt (readAt d i) j = readAt d (j ≫ i) := rfl

theorem comp_pair (i : R ⟶ S) (f : S ⟶ T) (g : S ⟶ U) :
    i ≫ pair f g = pair (i ≫ f) (i ≫ g) := by apply pair_ext <;> simp

/-- A transition function on the double overlap with the cocycle law on test schemes. -/
structure Transition (U : Over X) (D : Type v) [Group D] where
  d : LocallyConstant (pairObj U U).left D
  law {T : Over X} (f g h : T ⟶ U) :
    readAt d (pair f g) * readAt d (pair g h) = readAt d (pair f h)

namespace Transition

variable (c : Transition U D)

abbrev val (f g : T ⟶ U) := readAt c.d (pair f g)

theorem val_map (f g : T ⟶ U) (i : S ⟶ T) : readAt (c.val f g) i = c.val (i ≫ f) (i ≫ g) := by
  unfold val
  rw [readAt_comp, comp_pair]

abbrev ambient (U : Over X) (D : Type v) := (Over.pullback U.hom).op ⋙ constant U.left D

abbrev ev (p : LocallyConstant (pairObj T U).left D) (f : S ⟶ T) (g : S ⟶ U) := readAt p (pair f g)

omit [Group D] in
theorem ev_map (p : LocallyConstant (pairObj T U).left D) (i : S ⟶ T) (f : R ⟶ S) (g : R ⟶ U) :
    ev ((ambient U D).map i.op p) f g = ev p (f ≫ i) g := by
  let k := pair (fst S U ≫ i) (snd S U)
  have he : pair f g ≫ k = pair (f ≫ i) g := by unfold k; apply pair_ext <;> simp [pair_fst_assoc]
  change readAt (readAt p k) (pair f g) = _
  rw [readAt_comp, he]

/-- Compatible coordinates on the pullback of the chart. -/
def sections : Subfunctor (ambient U D) where
  obj T := {p | ∀ {S : Over X} (f : S ⟶ T.unop) (g h : S ⟶ U),
    c.val g h * ev p f h = ev p f g}
  map := by
    intro T S i p hp R f g h
    change c.val g h * ev ((ambient U D).map i.unop.op p) f h = ev ((ambient U D).map i.unop.op p) f g
    rw [ev_map, ev_map]
    exact hp _ g h

theorem sheaf : Presheaf.IsSheaf (Scheme.etaleTopology.over X) c.sections.toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  have ha : Presheaf.IsSheaf (Scheme.etaleTopology.over X) (ambient U D) :=
    (Over.pullback U.hom).op_comp_isSheaf_of_isSheaf _ _ _ (constant_isSheaf U.left D)
  apply (c.sections.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).mp ha)).2
  intro T p hp S f g h
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp (constant_isSheaf X D)) _
    ((Scheme.etaleTopology.over X).pullback_stable f hp)).isSeparatedFor.ext
  intro R i hi
  have he : (ambient U D).map (i ≫ f).op p ∈ c.sections.obj (op R) := hi
  have e := he (𝟙 R) (i ≫ g) (i ≫ h)
  rw [ev_map, ev_map, Category.id_comp] at e
  change readAt (c.val g h) i * readAt (ev p f h) i = readAt (ev p f g) i
  unfold ev
  rw [val_map, readAt_comp, readAt_comp, comp_pair, comp_pair]
  exact e

abbrev raw (p : c.sections.toFunctor.obj (op T)) : LocallyConstant (pairObj T U).left D := p.val

def translate (p : c.sections.toFunctor.obj (op T)) (d : LocallyConstant T.left D) :
    c.sections.toFunctor.obj (op T) := by
  refine ⟨c.raw p * readAt d (fst T U), ?_⟩
  intro S f g h
  change c.val g h * (ev p.val f h * readAt (readAt d (fst T U)) (pair f h)) =
    ev p.val f g * readAt (readAt d (fst T U)) (pair f g)
  rw [readAt_comp, readAt_comp, pair_fst, pair_fst, ← mul_assoc, p.property f g h]

theorem difference [Etale U.hom] (hu : Function.Surjective U.hom)
    (p q : c.sections.toFunctor.obj (op T)) :
    ∃! d, c.translate p d = q := by
  let b {S : Over X} (f : S ⟶ T) (g : S ⟶ U) := (ev p.val f g)⁻¹ * ev q.val f g
  have h {S R : Over X} (f : S ⟶ T) (g : S ⟶ U) (i : R ⟶ S) (j : R ⟶ U) :
      (constant X D).map i.op (b f g) = b (i ≫ f) j := by
    change (readAt (ev p.val f g) i)⁻¹ * readAt (ev q.val f g) i = _
    unfold ev
    rw [readAt_comp, readAt_comp, comp_pair]
    change (ev p.val (i ≫ f) (i ≫ g))⁻¹ * ev q.val (i ≫ f) (i ≫ g) = (ev p.val (i ≫ f) j)⁻¹ * ev q.val (i ≫ f) j
    rw [← p.property (i ≫ f) (i ≫ g) j, ← q.property (i ≫ f) (i ≫ g) j]
    group
  obtain ⟨d, hd⟩ := descend hu (constant_isSheaf X D) (T := T) b h
  have eq : readAt d (fst T U) = (c.raw p)⁻¹ * c.raw q := by
    have hh := hd (fst T U) (snd T U)
    have he : pair (fst T U) (snd T U) = 𝟙 _ := by apply pair_ext <;> simp
    unfold b ev at hh
    rw [he] at hh
    exact hh
  refine ⟨d, Subtype.ext ?_, fun e he => ?_⟩
  · change c.raw p * readAt d (fst T U) = c.raw q
    rw [eq, mul_inv_cancel_left]
  · have he' : c.raw p * readAt e (fst T U) = c.raw q :=
      congrArg Subtype.val he
    have he'' : readAt e (fst T U) = readAt d (fst T U) := by rw [eq, ← he', inv_mul_cancel_left]
    ext t
    obtain ⟨z, hz⟩ := hu (T.hom t)
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback t z hz.symm
    rw [← hw]
    exact DFunLike.congr_fun he'' w

/-- The tautological frame on the chart. -/
def taut : c.sections.toFunctor.obj (op U) := by
  refine ⟨c.val (snd U U) (fst U U), ?_⟩
  intro S f g h
  unfold ev
  rw [val_map, val_map, pair_fst, pair_snd, pair_fst, pair_snd]
  exact c.law _ _ _

def torsor [Etale U.hom] (hu : Function.Surjective U.hom) : EtaleRightTorsor X D where
  F := c.sections.toFunctor
  sheaf := c.sheaf
  act := c.translate
  act_one := by
    intro T p
    exact Subtype.ext (mul_one (c.raw p))
  act_mul := by
    intro T p d e
    exact Subtype.ext (mul_assoc (c.raw p) (readAt d (fst T U)) (readAt e (fst T U)))
  restrict_act := by
    intro S T i p d
    apply Subtype.ext
    let k := pair (fst S U ≫ i) (snd S U)
    change readAt (c.raw p) k * readAt (readAt d (fst T U)) k =
      readAt (c.raw p) k * readAt (readAt d i) (fst S U)
    unfold k
    rw [readAt_comp, pair_fst, readAt_comp]
  simply_transitive := c.difference hu
  locally_nonempty := by
    refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) PUnit (fun _ => U.left)
      (fun _ => U.hom) (fun x => ⟨⟨⟩, hu x⟩) (fun _ => inferInstance), fun _ => ⟨c.taut⟩⟩

theorem taut_map [Etale U.hom] (hu : Function.Surjective U.hom) (f g : S ⟶ U) :
    (c.torsor hu).F.map g.op c.taut =
      (c.torsor hu).act ((c.torsor hu).F.map f.op c.taut) (c.val f g) := by
  apply Subtype.ext
  change readAt (c.val (snd U U) (fst U U)) (pair (fst S U ≫ g) (snd S U)) =
    readAt (c.val (snd U U) (fst U U)) (pair (fst S U ≫ f) (snd S U)) * readAt (c.val f g) (fst S U)
  rw [val_map, val_map, val_map, pair_snd, pair_fst, pair_snd, pair_fst]
  exact (c.law _ _ _).symm

end Transition

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X}
  [ConnectedSpace X] [IsLocallyNoetherian X]

theorem orbit (ρ : endoscopicPiOne x →* D) (h : IsLocallyConstant ρ) :
    ∃ (Y : Cover X) (y : Fiber x Y) (e : Fiber x Y → D), e y = 1 ∧
      ∀ (γ : endoscopicPiOne x) z, e (transport γ Y z) = ρ γ * e z := by
  have : Finite ρ.range := h.range_finite.to_subtype
  let A := Shrink.{u} ρ.range
  let e : ρ.range ≃ A := equivShrink _
  let : MulAction (endoscopicPiOne x) A := {
    smul := fun γ a => e (ρ.rangeRestrict γ * e.symm a)
    one_smul := by
      intro a
      change e (ρ.rangeRestrict 1 * e.symm a) = a
      rw [map_one, one_mul, Equiv.apply_symm_apply]
    mul_smul := by
      intro γ δ a
      change e (ρ.rangeRestrict (γ * δ) * e.symm a) =
        e (ρ.rangeRestrict γ * e.symm (e (ρ.rangeRestrict δ * e.symm a)))
      rw [map_mul ρ.rangeRestrict, mul_assoc, Equiv.symm_apply_apply] }
  have he (γ : endoscopicPiOne x) (a : A) : (e.symm (γ • a)).val = ρ γ * (e.symm a).val := by
    change (e.symm (e _)).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  have ho (a : A) : IsOpen (MulAction.stabilizer (endoscopicPiOne x) a : Set (endoscopicPiOne x)) := by
    have eq : (MulAction.stabilizer (endoscopicPiOne x) a : Set (endoscopicPiOne x)) = {γ | ρ γ = 1} := by
      ext γ
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← e.symm.injective.eq_iff, Subtype.ext_iff,
        he, mul_eq_right]
      rfl
    rw [eq]
    exact h.isOpen_fiber 1
  let B := DiscreteActionRealization.ofOpenStabilizers x (geometricFiberFinite x) A ho
  obtain ⟨⟨j,y⟩, hy⟩ := B.fiberEquiv.surjective (e 1)
  refine ⟨B.coverAt j, y, fun z => (e.symm (B.fiberEquiv ⟨j,z⟩)).val, ?_, fun γ z => ?_⟩
  · dsimp only; rw [hy, Equiv.symm_apply_apply]; rfl
  · exact (congrArg (fun a => (e.symm a).val) (B.fiberEquiv_smul γ j z)).trans (he _ _)

theorem realize (ρ : endoscopicPiOne x →* D) (h : IsLocallyConstant ρ) :
    ∃ (P : EtaleRightTorsor X D) (p : P.Frame x), P.HasMonodromy x p ρ := by
  obtain ⟨Y, y, e, hy, he⟩ := orbit ρ h
  let u := fst Y.obj Y.obj
  let v := snd Y.obj Y.obj
  let l (z : Fiber x (both Y Y)) := (e (z ≫ u))⁻¹ * e (z ≫ v)
  have hl (γ : endoscopicPiOne x) (z : Fiber x (both Y Y)) : l (transport γ _ z) = l z := by
    unfold l
    rw [← move, ← move, he, he]
    group
  obtain ⟨d, hd⟩ := extend l hl
  have hd' (a b : Fiber x Y) : readAt d (pair a b) (IsLocalRing.closedPoint Ω) =
      (e a)⁻¹ * e b := by
    have hh := hd (pair a b)
    unfold l u v at hh
    rw [pair_fst, pair_snd] at hh
    exact hh
  let V := both (both Y Y) Y
  let i : V.obj ⟶ Y.obj := fst _ _ ≫ u
  let j : V.obj ⟶ Y.obj := fst _ _ ≫ v
  let k : V.obj ⟶ Y.obj := snd _ _
  have law : readAt d (pair i j) * readAt d (pair j k) = readAt d (pair i k) := by
    apply lc_ext x V
    intro w
    let t := IsLocalRing.closedPoint Ω
    change readAt (readAt d (pair i j)) w t * readAt (readAt d (pair j k)) w t =
      readAt (readAt d (pair i k)) w t
    rw [readAt_comp, readAt_comp, readAt_comp, comp_pair, comp_pair, comp_pair,
      hd', hd', hd']
    group
  let c : Transition Y.obj D := {
    d := d
    law := by
      intro T a b c
      let r := pair (pair a b) c
      have hi : r ≫ i = a := by unfold r i u; rw [← Category.assoc, pair_fst, pair_fst]
      have hj : r ≫ j = b := by unfold r j v; rw [← Category.assoc, pair_fst, pair_snd]
      have hk : r ≫ k = c := pair_snd _ _
      have h' := congrArg (fun t => readAt t r) law
      change readAt (readAt d (pair i j)) r * readAt (readAt d (pair j k)) r =
        readAt (readAt d (pair i k)) r at h'
      rw [readAt_comp, readAt_comp, readAt_comp, comp_pair, comp_pair, comp_pair, hi, hj, hk] at h'
      exact h' }
  let P := c.torsor (surj y)
  refine ⟨P, P.F.map y.op c.taut, h, Y, y, c.taut, rfl, fun γ => ?_⟩
  have hm : c.val y (transport γ Y y) = LocallyConstant.const _ (ρ γ) := by
    ext z
    rw [show z = IsLocalRing.closedPoint Ω from Subsingleton.elim (α := PrimeSpectrum Ω) _ _]
    exact (hd' _ _).trans (by rw [he, hy, inv_one, one_mul, mul_one]; rfl)
  rw [← hm]
  exact c.taut_map (surj y) y _

end Langlands.Ngo.EtaleRightTorsor.Monodromy
