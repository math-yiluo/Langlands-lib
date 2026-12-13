import Langlands.Representation.RealReductive.CartanRadialSections
import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.EllipticCartanStructure

/-! # The translated chamber denominator on the rho-cover -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section

open Langlands.Algebra Langlands.Archimedean Langlands.Analysis Langlands.Geometry.Manifold
  Langlands.LinearLieGroup MeasureTheory Set Filter Langlands.Algebra.HarishChandra
open scoped Manifold ContDiff Topology TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

open private toWeightBasis_rho from Langlands.Representation.RealReductive.CompactCartanSliceChamber

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) (hI : R.IsInnerType)
  {h : LieSubalgebra ℝ R.lieAlgebra}

local notation "S" => R.zeroReductive hI
local notation "t₀" => R.zeroCartanSubalgebra hI h
local notation "e" => LieEquiv.toLinearEquiv (RealReductiveGroup.cartanSliceEquiv (S) t₀)

/-- The compact Cartan Lie algebra of the zero group in the ambient coordinates. -/
def radialChartEquiv (h : LieSubalgebra ℝ R.lieAlgebra) :
    R.zeroCartanSubalgebra hI h ≃ₗ[ℝ] R.cartanZeroLieAlgebra h where
  toFun := R.zeroCartanToCartanZeroLieAlgebra hI h
  invFun Y := ⟨⟨Y.val, Y.property.2⟩, by
    change R.zeroLieInclusion hI _ ∈ h
    have he : R.zeroLieInclusion hI ⟨Y.val, Y.property.2⟩ = (R.cartanZeroToCartan h Y).val :=
      Subtype.ext (coe_cartanZeroToCartan Y).symm
    exact he.symm ▸ (R.cartanZeroToCartan h Y).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fixing the original Cartan entails fixing the Cartan in the zero group. -/
theorem radialChart_fixes (b : R.cartanSubgroup h) :
    ∀ Y ∈ t₀, (S).adjoint b.val Y = Y := by
  intro Y hY
  apply Subtype.ext
  rw [coe_adjoint_zeroReductive]
  exact congrArg Subtype.val (b.property (R.zeroLieInclusion hI Y) hY)

set_option maxHeartbeats 1500000
variable {X : R.zeroCartanSubalgebra hI h}
variable (B : (R.zeroReductive hI).CompactCartanSliceBasis (R.zeroCartanSubalgebra hI h) X)
private local instance : ChartedSpace (S).lieAlgebra R.zeroGroup := (S).expChartedSpace
private local instance : LieGroup 𝓘(ℝ, (S).lieAlgebra) ∞ R.zeroGroup := (S).lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, (S).lieAlgebra) (minSmoothness ℝ 3) R.zeroGroup := (S).lieGroup _
local notation "ρ" => B.toWeightBasis.rho (RealReductiveGroup.cartanSliceChamber (S) t₀ X)
local notation "a" => RealReductiveGroup.cartanSliceAdjointEigenvalue (S) B.basis
local notation "π₀" => R.zeroCartanProjection hI

set_option maxHeartbeats 800000 in
private theorem radialChart_eigenvalue (hh : R.IsEllipticCartan h) (g : R.cartanSubgroup h)
    (i : B.basis.NegativeLetterIndex) :
    a g.val i = (R.cartanRootCharacter h ((B.label i).comp (π₀ hh.1.1)) g : ℂ) := by
  have hn : B.label i ≠ 0 := fun he => (ne_of_lt i.property) (by rw [B.realWeight_eq, he]; rfl)
  have hr := (R.isCartanRoot_comp_zeroCartanProjection_iff hI hh.1.1 (B.label i)).mpr
    (B.isRoot_label i hn)
  let E := LieEnvelopingEquiv.complex (S).expChartLieEquiv
  let v := E.symm (B.basis.b i)
  have hv := (R.complexZeroLieInclusion_mem_cartanRootSpace_iff hI hh.1.1 (B.label i) v).mpr
    (B.mem_rootSpace i)
  have hc := complexAdjoint_eq_cartanRootCharacter_smul hh.1 hr g hv
  rw [R.complexAdjoint_complexZeroLieInclusion, ← map_smul] at hc
  have he := congrArg E (R.complexZeroLieInclusion_injective hI hc)
  dsimp only [v, E] at he
  rw [← (S).complexGroupAdjoint_apply_transport, map_smul, LieEquiv.apply_symm_apply] at he
  apply smul_left_injective ℂ (B.basis.b.ne_zero i)
  exact ((S).complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue
    (R.isCartanSubalgebra_zeroCartanSubalgebra hI hh.1.1) (R.radialChart_fixes hI g)
    B.basis i).symm.trans he

set_option maxHeartbeats 800000 in
private theorem radialChart_product (hh : R.IsEllipticCartan h) (g : R.cartanSubgroup h)
    {Q : Finset (h →ₗ[ℝ] ℂ)} (hQ : R.IsCartanPositiveSystem h Q)
    (hX : (R.zeroCartanPositiveSystem hI h Q : Set (t₀ →ₗ[ℝ] ℂ)) = (S).positiveRootsOf t₀ X) :
    (∏ i : B.basis.NegativeLetterIndex, (1 - a g.val i)) =
      ∏ α ∈ Q, (1 - (((R.cartanRootCharacter h α g)⁻¹ : ℂˣ) : ℂ)) := by
  classical
  let E := B.negativeLetterEquiv (R.isCompactCartan_zeroCartanSubalgebra hI hh)
  let p (i : B.basis.NegativeLetterIndex) := (E i).val.comp (π₀ hh.1.1)
  have hp (i) : p i ∈ Q := by
    have hm := hX.ge (E i).property
    obtain ⟨α, hα, he⟩ := Finset.mem_image.mp (show (E i).val ∈ R.zeroCartanPositiveSystem hI h Q from hm)
    unfold p
    rw [← he, ← R.cartanRoot_eq_comp_zeroCartanProjection hI hh.1.1 (hQ.isCartanRoot hα)]
    exact hα
  refine Finset.prod_bij (fun i _ => p i) (fun i _ => hp i) ?_ ?_ ?_
  · intro i _ j _ he
    apply E.injective
    apply Subtype.ext
    have he' := congrArg (R.zeroCartanRootRestriction hI h) he
    simpa only [p, R.zeroCartanRootRestriction_comp_projection] using he'
  · intro α hα
    have hm : R.zeroCartanRootRestriction hI h α ∈ (S).positiveRootsOf t₀ X := by
      rw [← hX]
      exact Finset.mem_image_of_mem _ hα
    obtain ⟨i, hi⟩ := E.surjective ⟨_, hm⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    unfold p
    rw [hi]
    exact (R.cartanRoot_eq_comp_zeroCartanProjection hI hh.1.1 (hQ.isCartanRoot hα)).symm
  · intro i _
    rw [R.radialChart_eigenvalue hI B hh, ← cartanRootCharacter_neg
      (daggerLie_mem_of_isThetaStableCartan hh.1)]
    change _ = 1 - (R.cartanRootCharacter h (-((-B.label i).comp (π₀ hh.1.1))) g : ℂ)
    rw [LinearMap.neg_comp, neg_neg]

local notation "L" => R.radialChartEquiv hI h

variable (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
  {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)

/-- The base point of a lifted exponential chart is the translated compact Cartan slice. -/
theorem radialChart_base (x : R.rhoCover h P) (y : t₀) :
    (x * R.rhoCoverExp hR hh.1 hP (L y)).val.1.val = x.val.1.val * (S).cartanSlice t₀ y :=
  congrArg (x.val.1.val * ·) (R.cartanZeroExp_zeroCartanToCartanZeroLieAlgebra hI y)

private theorem radialChart_aligned
    (hX : (R.zeroCartanPositiveSystem hI h P : Set (t₀ →ₗ[ℝ] ℂ)) = (S).positiveRootsOf t₀ X)
    (x : R.rhoCover h P) (y : t₀) :
    R.weylDenominator h P (x * R.rhoCoverExp hR hh.1 hP (L y)) =
      (x.val.2 : ℂ) * cartanChamberDenominator B.basis ρ e (a x.val.1.val) y := by
  let ht := R.isCompactCartan_zeroCartanSubalgebra hI hh
  have he : ρ (e (1 ⊗ₜ[ℝ] y)) = R.rhoFunctional h P (R.cartanZeroToCartan h (L y)) := by
    rw [toWeightBasis_rho (S) B X ht]
    change (S).cartanSliceForm t₀ _ ((S).cartanSliceEquiv t₀ _) = _
    rw [(S).cartanSliceForm_apply_equiv, ← hX, (S).rho_coe_finset_eq_rhoFunctional,
      R.rhoFunctional_zeroCartanPositiveSystem hI hh.1.1 hP]
    change _ = R.rhoFunctional h P (R.cartanZeroToCartan h (R.zeroCartanToCartanZeroLieAlgebra hI h y))
    rw [R.cartanZeroToCartan_zeroCartanToCartanZeroLieAlgebra]
    simp [zeroCartanRootRestriction]
  let xy := x * R.rhoCoverExp hR hh.1 hP (L y)
  rw [weylDenominator, ← R.radialChart_product hI B hh xy.val.1 hP hX,
    cartanChamberDenominator, he, ← mul_assoc]
  apply congrArg ((xy.val.2 : ℂ) * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show xy.val.1.val = _ from R.radialChart_base hI hR hh hP x y,
    (S).cartanSliceAdjointEigenvalue_mul_cartanSlice B.basis ht.1 (R.radialChart_fixes hI x.val.1)]

/-- In a translated chart the Weyl denominator is a constant multiple of the chamber
factor, even when the prescribed positive roots differ from those of the chart. -/
theorem exists_radialChart_denominator (hX : (S).IsRegularElement t₀ X) (x : R.rhoCover h P) :
    ∃ c : ℂ, ∀ y : t₀, R.weylDenominator h P (x * R.rhoCoverExp hR hh.1 hP (L y)) =
      c * cartanChamberDenominator B.basis ρ e (a x.val.1.val) y := by
  classical
  let ht := R.isCompactCartan_zeroCartanSubalgebra hI hh
  let Q₀ := (S).compactCartanPositiveFinset ht X
  let Q := R.liftZeroCartanPositiveSystem hI hh.1.1 Q₀
  have hQ : R.IsCartanPositiveSystem h Q := R.isCartanPositiveSystem_liftZeroCartanPositiveSystem
    hI hh.1.1 ((S).isCartanPositiveSystem_compactCartanPositiveFinset ht hX)
  have hal : (R.zeroCartanPositiveSystem hI h Q : Set (t₀ →ₗ[ℝ] ℂ)) = (S).positiveRootsOf t₀ X := by
    unfold Q
    rw [R.zeroCartanPositiveSystem_liftZeroCartanPositiveSystem]
    exact (S).coe_compactCartanPositiveFinset ht X
  let T := rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan hh.1) hP hQ
  let k := (-1 : ℂ) ^ (Q \ P).card
  refine ⟨k⁻¹ * ((T x).val.2 : ℂ), fun y => ?_⟩
  rw [mul_assoc, show x.val.1.val = (T x).val.1.val from rfl, ← R.radialChart_aligned hI B hR hh hQ hal (T x) y]
  unfold T
  rw [← rhoCoverTransferMap_mul_rhoCoverExp hR hh.1 hQ hP,
    weylDenominator_rhoCoverTransferMap, inv_mul_cancel_left₀ (show k ≠ 0 by unfold k; simp)]

end Langlands.RealReductive.RealReductiveGroup
