import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.GroupScheme.Cartan.LieInduction
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Torus.SeparatedCentralizerModel

/-! # The relative discriminant and equisingularity -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

universe v
variable {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of K))}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Tangent containment follows from the neutral-component condition. -/
theorem Equisingular.fixed_mem [CharZero K] [LocallyOfFiniteType G.X.hom]
    {M : SubgroupFunctor G} {σ : G ≅ G} (h : Equisingular M σ)
    {X : Additive (lieKernel G K)} (hx : Lie.targetMapLinear σ.hom K X = X) :
    X ∈ tangentSubmodule M := by
  obtain ⟨C, j, hj, _, hs, ha⟩ := exists_smooth_fixed σ
  have hm : X ∈ (endomorphismFixedSubgroup σ.hom).lie K := by
    rw [SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
    exact congrArg (fun x : Additive (lieKernel G K) => x.toMul.val) hx
  rw [hj.lie_eq_range_identityComponent K] at hm
  obtain ⟨Y, rfl⟩ := hm
  exact h C j hj _ (SubgroupFunctor.mem_range.mpr ⟨Y.toMul.val, rfl⟩)

namespace RelativeBlock

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
variable (i : T.toGrp ⟶ G)

/-- Sum of all nonzero weight spaces for the torus defining the Levi. -/
def transverse : Submodule K (Additive (lieKernel G K)) :=
  ⨆ (χ : characterLattice T) (_ : χ ≠ 0), weightSpace i χ

variable {i} {σ : G ≅ G} (hσ : i ≫ σ.hom = i)

private theorem map_weight (hσ : i ≫ σ.hom = i) (χ : characterLattice T) :
    (weightSpace i χ).map (Lie.targetMapLinear σ.hom K) = weightSpace i χ := by
  have h : i ≫ σ.hom = CommGroupScheme.groupHom (Iso.refl T).hom ≫ i := by
    rw [hσ]; exact (Category.id_comp i).symm
  rw [weightSpace_map_of_transport (Iso.refl T) σ h, characterLattice.congr_apply,
    Iso.refl_inv, Category.id_comp]

/-- The differential restricted to the zero weight subspace. -/
def leviAction (hσ : i ≫ σ.hom = i) : weightSpace i 0 ≃ₗ[K] weightSpace i 0 :=
  (Lie.targetEquiv σ K).ofSubmodules _ _ (map_weight hσ 0)

private theorem map_transverse (hσ : i ≫ σ.hom = i) :
    (transverse i).map (Lie.targetMapLinear σ.hom K) = transverse i := by
  simp only [transverse, Submodule.map_iSup, map_weight hσ]

/-- The differential restricted to the nonzero weights. -/
def action (hσ : i ≫ σ.hom = i) : transverse i ≃ₗ[K] transverse i :=
  (Lie.targetEquiv σ K).ofSubmodules _ _ (map_transverse hσ)

/-- The determinant on the directions transverse to the Levi. -/
def delta (hσ : i ≫ σ.hom = i) : K := (1 - (action hσ).toLinearMap).det

@[simp] theorem action_apply (x : transverse i) :
    (action hσ x).val = Lie.targetMapLinear σ.hom K x.val := rfl

@[simp] theorem leviAction_apply (x : weightSpace i 0) :
    (leviAction hσ x).val = Lie.targetMapLinear σ.hom K x.val := rfl

variable [LocallyOfFiniteType G.X.hom]

theorem complement (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) :
    IsCompl (weightSpace i 0) (transverse i) := by
  classical
  refine ⟨weightSpace_disjoint_iSup hT i (χ := 0)
    (p := fun χ : characterLattice T => χ ≠ 0) (by simp), ?_⟩
  rw [codisjoint_iff_le_sup]
  rw [← (isInternal_weightSpace_of_isSplitTorus K G T hT i).submodule_iSup_eq_top]
  refine iSup_le fun χ => ?_
  by_cases h : χ = 0
  · rw [h]; exact le_sup_left
  · exact (le_biSup (fun χ => weightSpace i χ) h).trans le_sup_right

private theorem det_criterion {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (b : V ≃ₗ[K] V) :
    (1 - b.toLinearMap).det ≠ 0 ↔ ∀ x, b x = x → x = 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot']
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearEquiv.coe_coe, sub_eq_zero]
  constructor <;> exact fun h X hX => h X hX.symm

theorem delta_ne_zero_iff (hσ : i ≫ σ.hom = i) :
    delta hσ ≠ 0 ↔ ∀ X : transverse i, action hσ X = X → X = 0 :=
  det_criterion (action hσ)

private theorem fixed_mem_left {V : Type*} [AddCommGroup V] [Module K V]
    {P Q : Submodule K V} (hc : IsCompl P Q) (f : V ≃ₗ[K] V)
    (hp : P.map f.toLinearMap = P) (hq : Q.map f.toLinearMap = Q)
    (hd : ∀ v, f.ofSubmodules Q Q hq v = v → v = 0) (x : V) (hx : f x = x) : x ∈ P := by
  let a := f.ofSubmodules P P hp
  let b := f.ofSubmodules Q Q hq
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  have h : (a u, b v) = (u, v) := by
    apply e.injective
    change f u.val + f v.val = u.val + v.val
    rw [← map_add]
    exact hx
  have hv : v = 0 := hd v (congrArg Prod.snd h)
  subst v
  change u.val + 0 ∈ P
  rw [add_zero]
  exact u.property

private theorem fixed_mem_weight (hT : IsSplitTorus T.toGrp) (hσ : i ≫ σ.hom = i)
    (hd : ∀ v, action hσ v = v → v = 0) (x : Additive (lieKernel G K))
    (hx : Lie.targetMapLinear σ.hom K x = x) : x ∈ weightSpace i 0 :=
  fixed_mem_left (K := K) (V := Additive (lieKernel G K))
    (P := weightSpace i 0) (Q := transverse i)
    (complement hT i) (Lie.targetEquiv σ K) (map_weight hσ 0) (map_transverse hσ)
    hd x hx

theorem equisingular_iff [CharZero K] (hT : IsSplitTorus T.toGrp) (hσ : i ≫ σ.hom = i) :
    Equisingular (torusCentralizer i) σ ↔ delta hσ ≠ 0 := by
  let _ := hT.isAffineHom
  have hc := complement hT i
  rw [delta_ne_zero_iff]
  constructor
  · intro he X hX
    have hx : Lie.targetMapLinear σ.hom K X.val = X.val := congrArg Subtype.val hX
    have hm : X.val ∈ weightSpace i 0 :=
      Lie.mem_weightSpace_zero_of_mem_torusCentralizer i X.val.toMul (he.fixed_mem hx)
    exact Subtype.ext (Submodule.disjoint_def.mp hc.disjoint X.val hm X.property)
  · intro hd
    apply equisingular_of_fixed (splitTorusCentralizer_isClosedRepresentable_overRing i hT)
    intro X hX
    exact Lie.mem_torusCentralizer_of_mem_weightSpace_zero i X.toMul
      (fixed_mem_weight hT hσ hd X hX)

private theorem conjugate_one_sub {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (a : V ≃ₗ[K] V) (b : W ≃ₗ[K] W) (e : V ≃ₗ[K] W)
    (h : ∀ x, e (a x) = b (e x)) :
    e.toLinearMap ∘ₗ (1 - a.toLinearMap) ∘ₗ e.symm.toLinearMap = 1 - b.toLinearMap := by
  ext x
  simp [h]

omit [LocallyOfFiniteType G.X.hom] in
theorem delta_eq_of_intertwine {σ' : G ≅ G} (hσ : i ≫ σ.hom = i) (hσ' : i ≫ σ'.hom = i)
    (e : G ≅ G) (he : i ≫ e.hom = i) (h : σ.hom ≫ e.hom = e.hom ≫ σ'.hom) :
    delta hσ = delta hσ' := by
  have hc : ∀ x, action he (action hσ x) = action hσ' (action he x) := by
    intro x
    apply Subtype.ext
    simpa only [action_apply, Lie.targetMapLinear_comp, LinearMap.comp_apply] using
      congrArg (fun f => Lie.targetMapLinear f K x.val) h
  rw [delta, delta, ← conjugate_one_sub _ _ _ hc, LinearMap.det_conj]

private theorem discriminant_blocks {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P Q : Submodule K V} (h : IsCompl P Q) (f : V ≃ₗ[K] V)
    (hp : P.map f.toLinearMap = P) (hq : Q.map f.toLinearMap = Q)
    (hd : (1 - (f.ofSubmodules Q Q hq).toLinearMap).det ≠ 0) :
    twistedDiscriminant K f = twistedDiscriminant K (f.ofSubmodules P P hp) *
      (1 - (f.ofSubmodules Q Q hq).toLinearMap).det := by
  let a := f.ofSubmodules P P hp
  let b := f.ofSubmodules Q Q hq
  refine Eq.trans ?_ (Unramified.twistedDiscriminant_prodCongr a b hd)
  let e := Submodule.prodEquivOfIsCompl _ _ h
  have hc : ∀ x, e (a.prodCongr b x) = f (e x) := by
    rintro ⟨u, v⟩
    exact (map_add f u.val v.val).symm
  change detModuloKernel (1 - f.toLinearMap) = detModuloKernel (1 - (a.prodCongr b).toLinearMap)
  rw [← conjugate_one_sub _ _ _ hc, LeviDiscriminant.detModuloKernel_conj]

theorem discriminant [CharZero K] (hT : IsSplitTorus T.toGrp) (hσ : i ≫ σ.hom = i)
    (he : Equisingular (torusCentralizer i) σ) :
    twistedDiscriminant K (Lie.targetEquiv σ K) = twistedDiscriminant K (leviAction hσ) * delta hσ :=
  discriminant_blocks (K := K) (V := Additive (lieKernel G K))
    (P := weightSpace i 0) (Q := transverse i)
    (complement hT i) (Lie.targetEquiv σ K)
    (map_weight hσ 0) (map_transverse hσ)
    ((equisingular_iff hT hσ).mp he)

end RelativeBlock
end Langlands.Endoscopy.Weighted
