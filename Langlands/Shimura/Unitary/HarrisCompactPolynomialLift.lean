import Langlands.Representation.Archimedean.RankOneCompactOrbitPolynomial
import Langlands.Shimura.Unitary.HarrisTensorCompactEvaluation

/-! # Lifting Harris compact sections to tensor polynomials -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura.HarrisPolynomialCoefficient

open Langlands.Algebra Langlands.Archimedean
open Langlands.Archimedean.RankOneQuadric Langlands.Archimedean.UnitaryFirstBlock
open Langlands.Archimedean.UnitaryFinitePolynomial
open MvPolynomial
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {d : I} {r : ℕ}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {σ : harrisWittLevi d r →ₗ⁅ℂ⁆ Module.End ℂ E}
  {τ : Representation ℂ (Matrix.unitaryGroup (Fin r) ℂ) E}

local notation "J" => Fin (r + 1)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "M" => Matrix.unitaryGroup (Fin r) ℂ
local notation "P" => MvPolynomial (J ⊕ J) ℂ

variable (C : HarrisPolynomialCoefficient d r σ τ)
  (ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V)
  (q : V →ₗ[ℂ] E)

private def liftedSection (v : V) (k : K) : C.Space :=
  C.compact k⁻¹ (C.sectionMap (q (ρ (harrisPositiveCompact d r k) v)))

private theorem continuous_liftedSection_coeff
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (v : V) (ℓ : C.Space →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ (C.liftedSection ρ q v k) := by
  let b := Module.finBasis ℂ C.Space
  let f (k : K) := C.sectionMap (q (ρ (harrisPositiveCompact d r k) v))
  have h (k : K) : ℓ (C.liftedSection ρ q v k) =
      ∑ i, b.coord i (f k) * ℓ (C.compact k⁻¹ (b i)) := by
    change ℓ (C.compact k⁻¹ (f k)) = _
    conv_lhs => rw [← b.sum_repr (f k)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((hgk.2.1 v (((b.coord i).comp C.sectionMap).comp q)).comp
      (continuous_harrisPositiveCompact d r)).mul ((C.compact_continuous (b i) ℓ).comp continuous_inv)

private theorem finite_leftTranslates_liftedSection_coeff
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (v : V) (ℓ : C.Space →ₗ[ℂ] ℂ) :
    FiniteDimensional ℂ (translateSpan (fun k : K => ℓ (C.liftedSection ρ q v k⁻¹))) := by
  let W := FiniteVectors.orbitSpan ρ v
  let : FiniteDimensional ℂ W := hgk.1 v
  let w (k : K) : W :=
    ⟨ρ (harrisPositiveCompact d r k⁻¹) v, FiniteVectors.action_mem_orbitSpan ρ _ v⟩
  let F : (W →ₗ[ℂ] C.Space) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun T k => ℓ (C.compact k (T (w k)))
      map_add' := fun T S => funext fun k => by simp
      map_smul' := fun c T => funext fun k => by simp }
  apply Submodule.finiteDimensional_of_le (S₂ := F.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  let T : W →ₗ[ℂ] C.Space :=
    ((C.compact s).comp C.sectionMap).comp (q.comp ((ρ (harrisPositiveCompact d r s⁻¹)).comp W.subtype))
  refine ⟨T, funext fun k => ?_⟩
  change ℓ (C.compact k (C.compact s (C.sectionMap (q (ρ (harrisPositiveCompact d r s⁻¹)
      (ρ (harrisPositiveCompact d r k⁻¹) v)))))) = ℓ (C.liftedSection ρ q v (k * s)⁻¹)
  rw [liftedSection, inv_inv, mul_inv_rev, map_mul, Module.End.mul_apply,
    map_mul (harrisPositiveCompact d r), map_mul ρ, Module.End.mul_apply]

private theorem liftedSection_mul_of_row
    (hM : ∀ (m : M) (w : V), q (ρ (harrisMiddleCompact d r m) w) = τ m (q w))
    (v : V) (s k : K)
    (hs : ∀ j, (s : Matrix J J ℂ) 0 j = (Pi.single 0 (1 : ℂ) : J → ℂ) j) :
    C.liftedSection ρ q v (s * k) = C.liftedSection ρ q v k := by
  obtain ⟨m, rfl⟩ := exists_firstUnitary_of_row s hs
  simp only [liftedSection, mul_inv_rev, map_mul, Module.End.mul_apply]
  change C.compact k⁻¹ (C.compact (firstUnitary m)⁻¹ (C.sectionMap
    (q (ρ (harrisMiddleCompact d r m) (ρ (harrisPositiveCompact d r k) v))))) = _
  rw [hM, C.section_compact,
    ← Module.End.mul_apply (C.compact (firstUnitary m)⁻¹) (C.compact (firstUnitary m)),
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- Every compact section supplied by a Harris pair vector is represented
by evaluating a polynomial with the prescribed finite-dimensional coefficients. -/
theorem exists_matching_compactPolynomialEval
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hM : ∀ (m : M) (w : V), q (ρ (harrisMiddleCompact d r m) w) = τ m (q w)) (v : V) :
    ∃ z : P ⊗[ℂ] C.Space, ∀ k : K,
      q (ρ (harrisPositiveCompact d r k) v) = C.compactPolynomialEval k z := by
  let b := Module.finBasis ℂ C.Space
  have hp (ℓ : C.Space →ₗ[ℂ] ℂ) :
      ∃ p : P, ∀ k : K, aeval (compactOrbitCoordinates 0 k) p = ℓ (C.liftedSection ρ q v k) := by
    let : FiniteDimensional ℂ (translateSpan (fun k : K => ℓ (C.liftedSection ρ q v k⁻¹))) :=
      C.finite_leftTranslates_liftedSection_coeff ρ q π hgk v ℓ
    exact exists_aeval_compactOrbit_of_finiteDimensional 0
      (C.continuous_liftedSection_coeff ρ q π hgk v ℓ)
      (fun s hs k => congrArg ℓ (C.liftedSection_mul_of_row ρ q hM v s k hs))
  choose p hp using fun i => hp (b.coord i)
  refine ⟨∑ i, p i ⊗ₜ[ℂ] b i, fun k => ?_⟩
  have he : C.polynomialEvalAt (compactOrbitCoordinates 0 k) (∑ i, p i ⊗ₜ[ℂ] b i) =
      C.liftedSection ρ q v k := by
    simp only [map_sum, polynomialEvalAt_tmul, hp, Module.Basis.coord_apply, Module.Basis.sum_repr]
  rw [compactPolynomialEval, LinearMap.comp_apply, he, LinearMap.comp_apply, liftedSection,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, C.project_section]

/-- The coinduced image of every vector belongs to the image of the
finitely generated tensor polynomial model. -/
theorem range_coinduction_le_polynomialCoinduction
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hq : ∀ X : 𝔩, ∀ v, q (π (X : 𝔤) v) = σ X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : 𝔤) v) = 0)
    (hM : ∀ (m : M) (w : V), q (ρ (harrisMiddleCompact d r m) w) = τ m (q w)) :
    (toParabolicCoinduction (𝔩).incl N σ π q hq hN).range ≤ C.polynomialCoinduction.range := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨z, hz⟩ := C.exists_matching_compactPolynomialEval ρ q π hgk hM v
  exact ⟨z, (C.coinduction_eq_of_compactPolynomialEval ρ π q hgk hq hN v z hz).symm⟩

end Langlands.Shimura.HarrisPolynomialCoefficient
