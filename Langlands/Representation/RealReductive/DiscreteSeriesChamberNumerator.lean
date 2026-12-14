import Langlands.Representation.RealReductive.CartanChamberDenominatorSquare
import Langlands.Representation.RealReductive.CartanWeightTransport
import Langlands.Representation.RealReductive.CompactCartanTensorExpansion
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # The discrete series numerator based at a compact Cartan point -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Manifold Topology Classical TensorProduct
open Langlands.Archimedean Langlands.Geometry.Manifold
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "W" => R.compactWeylGroup 𝔱

/-- The compact Weyl translate of the parameter, evaluated using a representative. -/
def discreteSeriesWeylRate (lam : 𝔱 →ₗ[ℝ] ℂ) (w : W) : 𝔱 →ₗ[ℝ] ℂ :=
  R.cartanConjForms (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht w.out) lam

/-- The determinant of the compact Weyl representative on the real Cartan. -/
def discreteSeriesWeylDet (w : W) : ℂ :=
  let n : N := w.out
  let hn := (compactCartanCharacterData R 𝔱 ht).2.1 (n : G) n.property
  ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ)

/-- The signed coefficient at a base point with logarithm `x`. The half-sum
is subtracted only in the phase evaluated at the base point. -/
def discreteSeriesChamberCoefficient (lam : 𝔱 →ₗ[ℝ] ℂ) (x : 𝔱) (w : W) : ℂ :=
  (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
    discreteSeriesWeylDet ht w *
    Complex.exp ((discreteSeriesWeylRate ht lam w - rho (R.positiveRootsOfForm 𝔱 lam)) x)

variable {X : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X)

theorem CompactCartanSliceBasis.sliceEigenvalue_eq (c : R.compactCartanSubgroup 𝔱)
    (i : Fin B.basis.n) : R.cartanSliceAdjointEigenvalue B.basis (c : G) i =
      B.adjointEigenvalue ht c i := by
  rw [cartanSliceAdjointEigenvalue, B.complexGroupAdjoint_apply_eigenvector ht c i, map_smul]
  simp

include ht in
set_option maxHeartbeats 1300000 in
theorem CompactCartanSliceBasis.sliceDenominator_eq (b : R.cartanSubgroup 𝔱) (y : 𝔱)
    (c : R.compactCartanSubgroup 𝔱) (hc : (c : G) = (b : G) * R.cartanSlice 𝔱 y) :
    R.cartanSliceDenominator B.basis B.toWeightBasis b y =
      Complex.exp (rho (R.positiveRootsOf 𝔱 X) y) *
        ∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue ht c i) := by
  unfold cartanSliceDenominator
  rw [R.compactCartanSliceBasis_rho B X ht]
  congr 1
  · congr 1
    change R.cartanSliceForm 𝔱 _ (R.cartanSliceEquiv 𝔱 (1 ⊗ₜ[ℝ] y)) = _
    rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]
  · apply Finset.prod_congr rfl
    intro i _
    rw [← B.sliceEigenvalue_eq ht c, hc]

set_option maxHeartbeats 2400000 in
/-- The character formula rewritten on the translated slice. The base point
may be singular. Regularity is required only at the translated point. -/
theorem discreteSeries_slice_numerator [Fintype W] (h₀ : R.zeroGroup = ⊤)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hpos : R.positiveRootsOfForm 𝔱 lam = R.positiveRootsOf 𝔱 X)
    {Θ : R.zeroGroup → ℂ} (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (b : R.cartanSubgroup 𝔱) (x : 𝔱) (hx : R.exp (x : R.lieAlgebra) = (b : G))
    (y : 𝔱) (hy : R.IsRegular ((b : G) * R.cartanSlice 𝔱 y)) :
    R.cartanSliceDenominator B.basis B.toWeightBasis b y *
      (Θ ∘ (R.fullSliceEquiv h₀).symm) ((b : G) * R.cartanSlice 𝔱 y) =
    ∑ w : W, discreteSeriesChamberCoefficient ht lam x w *
      Complex.exp (discreteSeriesWeylRate ht lam w y) := by
  obtain ⟨ξ, d, ζ, -, hd, hζ, hf⟩ := hΘ
  let s (z : 𝔱) : R.compactCartanSubgroup 𝔱 :=
    ⟨R.cartanSlice 𝔱 z, R.cartanSlice_mem_compactCartanSubgroup 𝔱 ht.1 z⟩
  let c := s x * s y
  have hc : (c : G) = (b : G) * R.cartanSlice 𝔱 y := congrArg (· * R.cartanSlice 𝔱 y) hx
  let g : R.zeroGroup := ⟨c, R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan ht
    (R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱 c.property)⟩
  have he : (R.fullSliceEquiv h₀).symm ((b : G) * R.cartanSlice 𝔱 y) = g := by
    rw [← hc]
    exact (R.fullSliceEquiv h₀).symm_apply_apply g
  have hg : R.IsRegular (c : G) := hc.symm ▸ hy
  have hchar := hf g c.property hg
  change Θ g * (∏ᶠ α ∈ R.positiveRootsOfForm 𝔱 lam, (1 - (ζ α c : ℂ))) =
    _ * ∑ᶠ w : W, d w * (ξ w c : ℂ) at hchar
  rw [hpos, finsum_eq_sum_of_fintype] at hchar
  rw [B.sliceDenominator_eq ht b y c hc, Function.comp_apply, he,
    B.prod_negativeFactors_eq ht c (fun α => (ζ α c : ℂ))
      (fun α hα => hζ α (hpos.symm ▸ hα) c), mul_assoc, mul_comm _ (Θ g), hchar,
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let n : N := w.out
  have hn := (compactCartanCharacterData R 𝔱 ht).2.1 (n : G) n.property
  have hi : ∀ Z ∈ 𝔱, R.adjoint (n : G)⁻¹ Z ∈ 𝔱 :=
    (compactCartanCharacterData R 𝔱 ht).2.1 _ (n⁻¹ : N).property
  have h := hd n hn hi
  rw [show (QuotientGroup.mk n : W) = w from Quotient.out_eq' w,
    R.weylAct_eq_cartanConjForms hi (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n)] at h
  have hdif : R.IsCharacterDifferential 𝔱 (ξ w)
      (discreteSeriesWeylRate ht lam w - rho (R.positiveRootsOfForm 𝔱 lam)) := h.1
  have hdet : d w = discreteSeriesWeylDet ht w := h.2
  rw [hdet, show c = s x * s y from rfl, map_mul, Units.val_mul,
    hdif x (s x) rfl, hdif y (s y) rfl, discreteSeriesChamberCoefficient, hpos,
    LinearMap.sub_apply _ _ y, Complex.exp_sub]
  field_simp

end RealReductiveGroup
end Langlands.RealReductive
