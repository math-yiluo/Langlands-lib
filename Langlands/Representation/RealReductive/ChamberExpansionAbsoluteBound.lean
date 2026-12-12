import Langlands.Analysis.PolynomialExponentialSeriesAbsoluteBound
import Langlands.Representation.RealReductive.ChamberExpansionDifferentiability

/-! # Compact absolute bounds for the open split chamber expansion -/

noncomputable section

set_option autoImplicit false

open Module Set

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance chamberAbsNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance chamberAbsNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- The absolute sums in a chamber expansion with bounded imaginary
exponents are uniformly bounded on compact subsets of the open chamber
when the two compact factors are fixed. -/
def ChamberExpansionAbsoluteBoundStatement : Prop :=
  ∀ (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) (f : G → ℂ),
    E.IsChamberExpansion f →
    (∀ U : P.splitPart, ∃ B : ℝ, 0 ≤ B ∧ ∀ ν ∈ E.exponents, |(ν U).im| ≤ B) →
    ∀ (k : R.maximalCompact × R.maximalCompact) (K : Set P.splitPart),
      K ⊆ P.openPositiveChamber → IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ K, (∑' ν : E.exponents, ‖E.term ν.val k H‖) ≤ C

set_option maxHeartbeats 650000 in
theorem chamberExpansionAbsoluteBound : ChamberExpansionAbsoluteBoundStatement P := by
  intro E f hch him k K hKU hK'
  classical
  let σ := Fin (finrank ℝ P.splitPart)
  let b := finBasis ℝ P.splitPart
  let e : P.splitPart ≃L[ℝ] (σ → ℝ) := b.equivFun.toContinuousLinearEquiv
  let U := e.symm ⁻¹' P.openPositiveChamber
  have hU : IsOpen U := P.isOpen_openPositiveChamber.preimage e.symm.continuous
  let p (ν : E.exponents) := E.polynomial ν.val k
  let z (ν : E.exponents) (i : σ) := ν.val (b i) - (P.rho (b i) : ℂ)
  choose B hB hb using fun i : σ => him (b i)
  have hz (ν : E.exponents) (i : σ) : |(z ν i).im| ≤ ∑ j, B j := by
    simp only [z, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (hb i ν.val ν.property).trans
      (Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i))
  let F (ν : E.exponents) (x : σ → ℝ) :=
    (p ν).eval (fun i => (x i : ℂ)) * Complex.exp (∑ i, z ν i * (x i : ℂ))
  have hF (ν : E.exponents) (x : σ → ℝ) : F ν x = E.term ν.val k (e.symm x) := by
    have hpoly : (p ν).eval (fun i => (x i : ℂ)) = E.coefficient ν.val k (e.symm x) := by
      change (p ν).eval (fun i => (x i : ℂ)) =
        (p ν).eval (fun i => (b.repr (e.symm x) i : ℂ))
      exact congrArg (fun y : σ → ℝ => (p ν).eval (fun i => (y i : ℂ))) (e.apply_symm_apply x).symm
    have hv : e.symm x = ∑ i, x i • b i := b.equivFun_symm_apply x
    dsimp only [F]
    rw [term, hpoly]
    congr 2
    rw [hv, map_sum, map_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [z, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
      ring
  have hs (x : σ → ℝ) (hx : x ∈ U) : Summable fun ν : E.exponents => ‖F ν x‖ := by
    simp only [hF]
    exact (hch (e.symm x) hx k).1.subtype E.exponents
  have hsub : e '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ P.openPositiveChamber
    rw [e.symm_apply_apply]
    exact hKU hx
  obtain ⟨C, hC, h⟩ := Langlands.Analysis.polynomialExponentialSeriesAbsoluteBound
    σ E.exponents p z E.degreeBound (∑ j, B j) (fun ν => E.totalDegree_le ν.val k)
      (Finset.sum_nonneg fun j _ => hB j) hz U hU hs (e '' K) hsub (hK'.image e.continuous)
  refine ⟨C, hC, fun H hH => ?_⟩
  have h' : (∑' ν : E.exponents, ‖F ν (e H)‖) ≤ C := h (e H) ⟨H, hH, rfl⟩
  simpa only [hF, e.symm_apply_apply] using h'

end Langlands.RealReductive.CoefficientExpansion
