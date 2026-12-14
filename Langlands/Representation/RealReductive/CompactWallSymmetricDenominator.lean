import Langlands.Representation.RealReductive.LimitWallChamber
import Langlands.Representation.RealReductive.SchmidSplitCartanNumerator
import Langlands.Representation.RealReductive.CartanRootCharacterExponential

/-! # Symmetric compact wall denominator and its derivative -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

private theorem symmetric_prod_rho {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset (E →ₗ[ℝ] ℂ)) (x : E) :
    schmidSymmetricDenominator S (fun β => β x) = Complex.exp (rho (S : Set _) x) *
      ∏ β ∈ S, (1 - Complex.exp (-(β x))) := by
  have he : rho (S : Set _) x = ∑ β ∈ S, β x / 2 := by
    rw [rho, finsum_mem_coe_finset (fun β => β) S, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul, ← Finset.sum_div, div_eq_inv_mul]
  rw [he, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [mul_sub, mul_one, ← Complex.exp_add, show β x / 2 + -β x = -(β x / 2) by ring]

set_option maxHeartbeats 1600000 in
theorem CompactCartanSliceBasis.symmetric_denominator {t : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCompactCartan t) {Y : t} (D : R.CompactCartanSliceBasis t Y)
    {S : Finset (t →ₗ[ℝ] ℂ)} (hS : R.positiveRootsOf t Y = (S : Set _))
    (b : R.cartanSubgroup t) (x : t) (hx : R.exp (x : R.lieAlgebra) = (b : G)) (y : t) :
    Complex.exp (rho (S : Set _) x) * R.cartanSliceDenominator D.basis D.toWeightBasis b y =
      schmidSymmetricDenominator S (fun β => β (x + y)) := by
  let c : R.compactCartanSubgroup t :=
    ⟨R.cartanSlice t (x + y), R.cartanSlice_mem_compactCartanSubgroup t ht.1 _⟩
  have hc : (c : G) = (b : G) * R.cartanSlice t y :=
    (R.cartanSlice_add t ht.1 x y).trans (congrArg (· * R.cartanSlice t y) hx)
  have he (β : t →ₗ[ℝ] ℂ) (_ : β ∈ R.positiveRootsOf t Y) (v : R.complexLieAlgebra)
      (hv : v ∈ R.rootSpace t (-β)) : R.complexAdjoint (c : G) v =
        Complex.exp (-(β (x+y))) • v := R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hv (x+y)
  rw [D.sliceDenominator_eq ht b y c hc,
    D.prod_negativeFactors_eq ht c (fun β => Complex.exp (-(β (x+y)))) he,
    hS, finprod_mem_coe_finset, symmetric_prod_rho, map_add, Complex.exp_add, mul_assoc]

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "k" => P.inverseCayleyCartan (And.left hh)

/-- Normal derivative at a compact logarithm in symmetric normalization. -/
def symmetricWallDerivative (S : Finset (k →ₗ[ℝ] ℂ)) (x : k) : ℂ :=
  rankOneWallDerivative (fun p : Z × ℝ =>
    schmidSymmetricDenominator S (fun β => β (x + P.compactWallChart hh p))) 0

include hα hb in
set_option maxHeartbeats 1700000 in
theorem compactWallDerivative_eq_symmetric (ht : R.IsCompactCartan k)
    {Y : k} (D : R.CompactCartanSliceBasis k Y) {S : Finset (k →ₗ[ℝ] ℂ)}
    (hS : R.positiveRootsOf k Y = (S : Set _)) (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    Complex.exp (rho (S : Set _) x) * rankOneWallDerivative
      (P.compactWallDenominator hh D.basis b (D.toWeightBasis.rho (R.cartanSliceChamber k Y))) 0 =
        P.symmetricWallDerivative hh S x := by
  let b' := P.compactWallPoint hh hα hb
  let A := P.compactWallDenominator hh D.basis b (D.toWeightBasis.rho (R.cartanSliceChamber k Y))
  have he (p : Z × ℝ) : schmidSymmetricDenominator S (fun β => β (x + P.compactWallChart hh p)) =
      Complex.exp (rho (S : Set _) x) * A p := by
    let y := P.compactWallChart hh p
    have hd : A p = R.cartanSliceDenominator D.basis D.toWeightBasis b' y :=
      cartanChamberDenominator_eq_slice D.basis D.toWeightBasis b'
        (P.isThetaStableCartan_inverseCayleyCartan hh) y
    rw [hd]
    exact (D.symmetric_denominator ht hS b' x hx y).symm
  unfold symmetricWallDerivative rankOneWallDerivative
  simp_rw [he]
  rw [deriv_const_mul_field]

theorem symmetricWallDerivative_flip (S : Finset (k →ₗ[ℝ] ℂ)) (β : k →ₗ[ℝ] ℂ)
    (hβ : β ∉ S) (hn : -β ∉ S) (x : k) :
    P.symmetricWallDerivative hh (insert (-β) S) x = - P.symmetricWallDerivative hh (insert β S) x := by
  have he (y : k) := schmidSymmetricDenominator_flip S β hβ hn (fun a => a y) rfl
  unfold symmetricWallDerivative rankOneWallDerivative
  simp_rw [he]
  rw [deriv.fun_neg]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
