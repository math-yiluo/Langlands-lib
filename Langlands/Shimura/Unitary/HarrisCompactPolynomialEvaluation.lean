import Langlands.Algebra.ParabolicCoinductionRestriction
import Langlands.Representation.Archimedean.RankOneCompactPolynomialJets
import Langlands.Shimura.Unitary.HarrisScalarPolynomialCoinduction

/-! # Comparing compact polynomial evaluations in Harris coinduction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.RankOneQuadric
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℂ V] (d : I) (r : ℕ)
local notation "J" => Fin (r + 1)
local notation "D" => Fin (r + 2)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "P" => MvPolynomial (J ⊕ J) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "K" => Matrix.unitaryGroup J ℂ

/-- The image of the positive-block compact Lie inclusion. -/
def harrisPositiveBlockLieAlgebra : LieSubalgebra ℂ 𝔤 :=
  (harrisPositiveCompactLie d r).range

local notation "𝔨₊" => harrisPositiveBlockLieAlgebra d r

private theorem harrisProjectiveMatrix_positiveCompactLie (Y : Matrix J J ℂ) :
    harrisProjectiveMatrix d r (harrisPositiveCompactLie d r Y) = projectiveCompactBlock Y := by
  have hs (i : J) : (harrisProjectiveIndex r).symm (some i) = i.castSucc := by
    rw [← harrisProjectiveIndex_castSucc r i, Equiv.symm_apply_apply]
  have hz : (harrisProjectiveIndex r).symm none = Fin.last (r + 1) :=
    finSuccEquiv'_symm_none _
  change Matrix.reindex (harrisProjectiveIndex r) (harrisProjectiveIndex r)
    ((harrisPositiveCompactLie d r Y).matrices d) = _
  rw [harrisPositiveCompactLie_matrices, Pi.single_eq_same]
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [Matrix.reindex_apply, hs, hz, projectiveCompactBlock]

private theorem lift_comp_harrisPositiveBlock {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W) :
    (lift ℂ τ).comp (LieEnvelopingEquiv.map (𝔨₊).incl) = lift ℂ (τ.comp (𝔨₊).incl) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change lift ℂ τ (LieEnvelopingEquiv.map (𝔨₊).incl (ι ℂ X)) = lift ℂ (τ.comp (𝔨₊).incl) (ι ℂ X)
  rw [LieEnvelopingEquiv.map_generator, lift_ι_apply, lift_ι_apply]
  rfl

variable
  (ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V)
  (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)
  (parameter : Bool → ℂ) (q : V →ₗ[ℂ] ℂ)

private def matchingEvaluations (v : V) (p : P) : Prop :=
  ∀ k : K, q (ρ (harrisPositiveCompact d r k) v) = aeval (compactOrbitCoordinates 0 k) p

private theorem matchingEvaluations_skew
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (v : V) (p : P) (h : matchingEvaluations d r ρ q v p)
    (Y : Matrix J J ℂ) (hY : star Y = -Y) :
    matchingEvaluations d r ρ q (π (harrisPositiveCompactLie d r Y) v)
      (harrisScalarPolynomialLie d r parameter (harrisPositiveCompactLie d r Y) p) := by
  intro k
  let γ : ℝ → K := fun t => skewExp (t • Y) (star_real_smul_of_skew hY t)
  have ht := isHarrisTangent_harrisPositiveCompact d r γ Y
    (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY)
  have hv := hgk.2.2.1 (fun t => harrisPositiveCompact d r (γ t))
    (harrisPositiveCompactLie d r Y) ht v (q.comp (ρ (harrisPositiveCompact d r k)))
  have hp := hasDerivAt_aeval_compactOrbit 0 k γ Y hY (skewExp_zero_smul hY)
    (hasDerivAt_skewExp_entry hY) parameter p
  have hfun : (fun t => q.comp (ρ (harrisPositiveCompact d r k))
      (ρ (harrisPositiveCompact d r (γ t)) v)) =
      fun t => aeval (compactOrbitCoordinates 0 (k * γ t)) p := by
    funext t
    change q (ρ (harrisPositiveCompact d r k) (ρ (harrisPositiveCompact d r (γ t)) v)) = _
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul]
    exact h (k * γ t)
  rw [hfun] at hv
  have he := hv.unique hp
  change q (ρ (harrisPositiveCompact d r k) (π (harrisPositiveCompactLie d r Y) v)) =
    aeval (compactOrbitCoordinates 0 k)
      (projectiveLie parameter (harrisProjectiveMatrix d r (harrisPositiveCompactLie d r Y)) p)
  rw [harrisProjectiveMatrix_positiveCompactLie]
  exact he

private theorem matchingEvaluations_compact
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (v : V) (p : P) (h : matchingEvaluations d r ρ q v p) (Y : Matrix J J ℂ) :
    matchingEvaluations d r ρ q (π (harrisPositiveCompactLie d r Y) v)
      (harrisScalarPolynomialLie d r parameter (harrisPositiveCompactLie d r Y) p) := by
  let A : Matrix J J ℂ := skewAdjointPart ℝ Y
  let B : Matrix J J ℂ := selfAdjointPart ℝ Y
  let Z := (-Complex.I) • B
  have hA : star A = -A := (skewAdjoint.mem_iff.mp (skewAdjointPart ℝ Y).2)
  have hB : star B = B := (selfAdjoint.mem_iff.mp (selfAdjointPart ℝ Y).2)
  have hZ : star Z = -Z := by
    simp [Z, star_smul, hB, neg_smul]
  have hdec : Y = A + Complex.I • Z := by
    rw [show Complex.I • Z = B by simp [Z, smul_smul, Complex.I_mul_I]]
    exact (StarModule.selfAdjointPart_add_skewAdjointPart ℝ Y).symm.trans (add_comm B A)
  have ha := matchingEvaluations_skew d r ρ π parameter q hgk v p h A hA
  have hz := matchingEvaluations_skew d r ρ π parameter q hgk v p h Z hZ
  intro k
  rw [hdec]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [ha k, hz k]

private theorem matchingEvaluations_enveloping
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (u : U 𝔨₊) (v : V) (p : P) (h : matchingEvaluations d r ρ q v p) :
    matchingEvaluations d r ρ q (lift ℂ (π.comp (𝔨₊).incl) u v)
      (lift ℂ ((harrisScalarPolynomialLie d r parameter).comp (𝔨₊).incl) u p) := by
  induction u using envInduction generalizing v p with
  | algebraMap c =>
    intro k
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, h k]
  | ι X =>
    obtain ⟨Y, hY⟩ : ∃ Y : Matrix J J ℂ, harrisPositiveCompactLie d r Y = (X : 𝔤) := X.2
    rw [lift_ι_apply, lift_ι_apply]
    change matchingEvaluations d r ρ q (π (X : 𝔤) v)
      (harrisScalarPolynomialLie d r parameter (X : 𝔤) p)
    rw [← hY]
    exact matchingEvaluations_compact d r ρ π parameter q hgk v p h Y
  | mul u w hu hw =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hu _ _ (hw _ _ h)
  | add u w hu hw =>
    intro k
    simp only [map_add, LinearMap.add_apply, hu _ _ h k, hw _ _ h k]

/-- A vector with the same compact evaluation as a scalar polynomial
has the same image in parabolic coinduction. -/
theorem harrisCoinduction_eq_scalarPolynomial_of_compact
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hq : ∀ X : 𝔩, ∀ v, q (π (X : 𝔤) v) = harrisScalarLeviCharacter d r parameter X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : 𝔤) v) = 0)
    (v : V) (p : P)
    (h : ∀ k : K, q (ρ (harrisPositiveCompact d r k) v) = aeval (compactOrbitCoordinates 0 k) p) :
    toParabolicCoinduction (𝔩).incl N (harrisScalarLeviCharacter d r parameter) π q hq hN v =
      harrisScalarPolynomialCoinduction d r parameter p := by
  apply parabolicCoinduction_restrict_injective (𝔩).incl N 𝔨₊
    (harrisScalarLeviCharacter d r parameter)
  · intro X
    obtain ⟨Y, Z, A, h⟩ := exists_harrisWitt_levi_add_positive_add_compactBlock d r X
    exact ⟨Y, Z, ⟨_, ⟨A, rfl⟩⟩, h⟩
  · apply LinearMap.ext
    intro u
    have he := matchingEvaluations_enveloping d r ρ π parameter q hgk u v p h 1
    change q (ρ (harrisPositiveCompact d r 1) (lift ℂ (π.comp (𝔨₊).incl) u v)) =
      aeval (compactOrbitCoordinates 0 (1 : K))
        (lift ℂ ((harrisScalarPolynomialLie d r parameter).comp (𝔨₊).incl) u p) at he
    rw [map_one, map_one, Module.End.one_apply, compactOrbitCoordinates_one] at he
    rw [← lift_comp_harrisPositiveBlock d r π,
      ← lift_comp_harrisPositiveBlock d r (harrisScalarPolynomialLie d r parameter)] at he
    change q ((lift ℂ π).comp (LieEnvelopingEquiv.map (𝔨₊).incl) u v) =
      harrisScalarPolynomialEval r
        ((lift ℂ (harrisScalarPolynomialLie d r parameter)).comp
          (LieEnvelopingEquiv.map (𝔨₊).incl) u p)
    exact he

end Langlands.Shimura
