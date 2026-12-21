import Langlands.Representation.RealReductive.SmoothInductionHilbertEquiv
import Langlands.Representation.RealReductive.HilbertAlgebraicGrowth
import Langlands.Representation.Archimedean.CoverSchwartzBasisBounds
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Moderate growth of the Fréchet representation on smooth sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Langlands.Archimedean
open scoped NNReal

namespace Langlands.RealReductive

universe u v b

/-- Every continuous seminorm of the translate has a polynomial bound in the algebraic scale,
with a continuous seminorm of the original vector as coefficient. -/
def FrechetRepresentation.HasModerateGrowth {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v,b} G) : Prop :=
  ∀ p : Seminorm ℂ π.Space, Continuous p → ∃ m : ℕ, ∃ q : Seminorm ℂ π.Space,
    Continuous q ∧ ∀ g : G, ∀ x : π.Space, p (π.action g x) ≤ R.algebraicScale g ^ m * q x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace HilbertSmooth

variable (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)

local notation "𝔤" => R.lieAlgebra
local notation "V" => HilbertSmooth R π
local notation "s" => R.algebraicScale

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

/-- A word of length `n` costs at most `2n` powers beyond the Hilbert bound. -/
theorem exists_derivative_bound {D : ℝ} (hD : 0 ≤ D) {m : ℕ}
    (h : ∀ g : G, ‖π.action g‖ ≤ D * s g ^ m) (w : List 𝔤) :
    ∃ q : Seminorm ℂ V, Continuous q ∧ ∀ (g : G) (x : V),
      ‖derivative R π w (action R π g x)‖ ≤ s g ^ (m + 2 * w.length) * q x := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    let C : ℝ≥0 := ⟨D, hD⟩
    refine ⟨C • (normSeminorm ℂ π.Space).comp
      (derivative R π []).toLinearMap, continuous_const.mul (derivative R π []).continuous.norm, ?_⟩
    intro g x
    rw [derivative_nil_action, List.length_nil, mul_zero, add_zero]
    change _ ≤ s g ^ m * (D * ‖derivative R π [] x‖)
    refine ((π.action g).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right (h g) (norm_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  | append_singleton w X ih =>
    obtain ⟨q, hq, hb⟩ := ih
    let B := Module.finBasis ℝ 𝔤
    let L (j : Fin (Module.finrank ℝ 𝔤)) := (B.coord j).toContinuousLinearMap
    let C (j) : ℝ≥0 := ⟨‖L j‖ * ‖X‖, by positivity⟩
    let Q j := C j • q.comp (operator R π (B j))
    refine ⟨∑ j, Q j, Seminorm.continuous_finsetSum (fun j _ => ?_), ?_⟩
    · change Continuous fun x => (C j : ℝ) * q (operator R π (B j) x)
      exact continuous_const.mul (hq.comp (continuous_operator R π _))
    intro g x
    have hAd : ‖R.adjoint g⁻¹ X‖ ≤ s g ^ 2 * ‖X‖ :=
      norm_adjoint_cover_le R (MonoidHom.id G) g X
    have hCoeff (j) : ‖B.coord j (R.adjoint g⁻¹ X)‖ ≤ C j * s g ^ 2 := by
      refine ((L j).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_left hAd (norm_nonneg _)).trans ?_
      change _ ≤ (‖L j‖ * ‖X‖) * s g ^ 2
      exact le_of_eq (by ring)
    have hsum : (∑ j, Q j) x = ∑ j, Q j x := by
      change FunLike.coeAddMonoidHom _ _ _ (∑ j, Q j) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    rw [derivative_append_action R π B, hsum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    refine (mul_le_mul (hCoeff j) (hb g (operator R π (B j) x)) (norm_nonneg _)
      (mul_nonneg (C j).coe_nonneg (sq_nonneg _))).trans ?_
    change _ ≤ s g ^ (m + 2 * (w ++ [X]).length) * (C j * q (operator R π (B j) x))
    rw [List.length_append, List.length_singleton, mul_add, mul_one, ← add_assoc, pow_add _ _ 2]
    exact le_of_eq (by ring)

/-- Polynomial bounds for every continuous complex seminorm of a smooth Hilbert vector. -/
theorem exists_seminorm_bound (p : Seminorm ℂ V) (hp : Continuous p) :
    ∃ m : ℕ, ∃ q : Seminorm ℂ V, Continuous q ∧ ∀ (g : G) (x : V),
      p (action R π g x) ≤ s g ^ m * q x := by
  have hw := withSeminorms_pi (E := fun _ : List 𝔤 => π.Space)
    (κ := fun _ => Unit) (p := fun _ _ => normSeminorm ℂ π.Space)
    (fun _ => norm_withSeminorms ℂ π.Space)
  have hw' := (isEmbedding_coordinates R π).isInducing.withSeminorms hw
  refine Seminorm.induction_add_of_continuous hw'
    (motive := fun r => ∃ m : ℕ, ∃ q : Seminorm ℂ V, Continuous q ∧ ∀ (g : G) (x : V),
      r (action R π g x) ≤ s g ^ m * q x) ?_ ?_ ?_ ?_ ?_ hp
  · rintro ⟨w, _⟩
    obtain ⟨D, hD, m, h⟩ := HilbertRepresentation.exists_norm_action_algebraicScale_le R π
    exact ⟨_, exists_derivative_bound R π hD h w⟩
  · exact ⟨0, 0, continuous_const, fun g x => by simp⟩
  · rintro r t ⟨m, q, hq, h⟩ ⟨n, u, hu, h'⟩
    refine ⟨max m n, q + u, hq.add hu, fun g x => ?_⟩
    change r _ + t _ ≤ s g ^ max m n * (q x + u x)
    rw [mul_add]
    exact add_le_add ((h g x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (R.one_le_algebraicScale g) (le_max_left _ _)) (apply_nonneg q x)))
      ((h' g x).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (R.one_le_algebraicScale g) (le_max_right _ _)) (apply_nonneg u x)))
  · rintro r t hrt ⟨m, q, hq, h⟩
    exact ⟨m, q, hq, fun g x => (hrt _).trans (h g x)⟩
  · rintro r C ⟨m, q, hq, h⟩
    refine ⟨m, C • q, continuous_const.mul hq, fun g x => ?_⟩
    change (C : ℝ) * r _ ≤ s g ^ m * ((C : ℝ) * q x)
    exact (mul_le_mul_of_nonneg_left (h g x) C.coe_nonneg).trans (le_of_eq (mul_left_comm _ _ _))

end HilbertSmooth

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual) (hσ : σ.IsUnitary)

/-- Smooth normalized induction has moderate growth for every complex exponent. -/
theorem hasModerateGrowth_smoothInductionFrechet :
    FrechetRepresentation.HasModerateGrowth R (P.smoothInductionFrechet σ ν hσ) := by
  let E : (P.smoothInductionFrechet σ ν hσ).Space ≃L[ℂ]
      HilbertSmooth R (P.normalizedInduction σ ν) := P.smoothInductionHilbertEquiv σ ν hσ
  intro p hp
  obtain ⟨m, q, hq, hb⟩ := HilbertSmooth.exists_seminorm_bound R (P.normalizedInduction σ ν)
    (p.comp E.symm.toLinearEquiv.toLinearMap) (hp.comp E.symm.continuous)
  refine ⟨m, q.comp E.toLinearEquiv.toLinearMap, hq.comp E.continuous, fun g x => ?_⟩
  have he : E ((P.smoothInductionFrechet σ ν hσ).action g x) =
      HilbertSmooth.action R (P.normalizedInduction σ ν) g (E x) :=
    P.smoothInductionHilbertEquiv_apply_action σ ν hσ g x
  have h := hb g (E x)
  change p (E.symm _) ≤ R.algebraicScale g ^ m * q (E x) at h
  rw [← he, E.symm_apply_apply] at h
  exact h

end ParabolicPair
end Langlands.RealReductive
