import Langlands.Representation.Archimedean.CompactSchurOrthogonality
import Langlands.Representation.Unitary.CompactUnitaryHilbertBasis
import Mathlib.MeasureTheory.Function.L2Space

/-! # Orthonormality of compact matrix coefficients -/

noncomputable section

open MeasureTheory Submodule Langlands.Analysis
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "ν" => compactProbabilityHaar K

private theorem memLp_two_of_continuous_compact {f : K → ℂ} (hf : Continuous f) :
    MemLp f 2 ν :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    ((hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The class in Haar probability `L²` of a continuous scalar function on a compact group. -/
def compactContinuousToL2 (f : K → ℂ) (hf : Continuous f) : Lp ℂ 2 ν :=
  (memLp_two_of_continuous_compact hf).toLp f

theorem compactContinuousToL2_ae (f : K → ℂ) (hf : Continuous f) :
    compactContinuousToL2 f hf =ᵐ[ν] f :=
  (memLp_two_of_continuous_compact hf).coeFn_toLp

theorem norm_sq_compactContinuousToL2 (f : K → ℂ) (hf : Continuous f) :
    ‖compactContinuousToL2 f hf‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 ∂ν := by
  have h : ⟪compactContinuousToL2 f hf, compactContinuousToL2 f hf⟫_ℂ =
      ∫ k, (‖f k‖ ^ 2 : ℝ) ∂ν := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ((compactContinuousToL2_ae f hf).mono fun k hk => ?_)
    dsimp only
    rw [hk, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)

variable (ρ : Representation ℂ K E) (hcont : ∀ x, Continuous (fun k => ρ k x))

/-- The complex conjugate of a matrix coefficient, multiplied by the square root
of the dimension, as an element of Haar probability `L²`. -/
def compactConjCoefficientL2 (d : ℕ) (u v : E) : Lp ℂ 2 ν :=
  compactContinuousToL2 (fun k => (Real.sqrt d : ℂ) * ⟪ρ k v, u⟫_ℂ)
    (continuous_const.mul ((hcont v).inner continuous_const))

theorem compactConjCoefficientL2_ae (d : ℕ) (u v : E) :
    compactConjCoefficientL2 ρ hcont d u v =ᵐ[ν]
      fun k => (Real.sqrt d : ℂ) * ⟪ρ k v, u⟫_ℂ :=
  compactContinuousToL2_ae _ _

private theorem inner_compactConjCoefficientL2 (d e : ℕ) (u v w z : E) :
    ⟪compactConjCoefficientL2 ρ hcont d u v, compactConjCoefficientL2 ρ hcont e w z⟫_ℂ =
      ((Real.sqrt d : ℂ) * (Real.sqrt e : ℂ)) *
        ∫ k, ⟪ρ k z, w⟫_ℂ * ⟪u, ρ k v⟫_ℂ ∂ν := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ((compactConjCoefficientL2_ae ρ hcont d u v).and
    (compactConjCoefficientL2_ae ρ hcont e w z) |>.mono fun k ⟨hu, hw⟩ => ?_)
  dsimp only
  rw [hu, hw]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

variable [CompleteSpace E] (hρ : ∀ k x, ‖ρ k x‖ = ‖x‖)

include hcont hρ in
private theorem integral_subspace_coefficients {P : Submodule ℂ E}
    [FiniteDimensional ℂ P] (hP : IsIrreducibleSubrepresentation ρ P) (u v w z : P) :
    ∫ k, ⟪ρ k z, (w : E)⟫_ℂ * ⟪(u : E), ρ k v⟫_ℂ ∂ν =
      (⟪z, v⟫_ℂ / (Module.finrank ℂ P : ℂ)) * ⟪u, w⟫_ℂ := by
  let σ := (⟨P, fun k _ hx => hP.2.2.1 k _ hx⟩ : Subrepresentation ρ).toRepresentation
  have : CompleteSpace P := hP.1.completeSpace_coe
  have : σ.IsIrreducible := isIrreducible_restrict_of_finiteDimensional hP
  have hu (k : K) (x : P) : ‖σ k x‖ = ‖x‖ := hρ k x
  have hc (x : P) : Continuous (fun k => σ k x) := (hcont x).subtype_mk _
  change ∫ k, ⟪σ k z, w⟫_ℂ * ⟪u, σ k v⟫_ℂ ∂ν = _
  rw [← inner_compactRankOneIntertwiner σ hc,
    compactRankOneIntertwiner_eq_smul_one σ hu hc, smul_apply, one_apply_eq_self, inner_smul_right]

/-- Normalized conjugate matrix coefficients of pairwise inequivalent irreducible
summands of a compact unitary action form an orthonormal family in Haar probability `L²`. -/
theorem orthonormal_compactConjCoefficientL2 {T : Type*} (P : T → Submodule ℂ E)
    [∀ t, FiniteDimensional ℂ (P t)]
    (hP : ∀ t, IsIrreducibleSubrepresentation ρ (P t))
    (hne : ∀ ⦃t s⦄, t ≠ s →
      ¬ UnitarilyEquivalentSubspaces (boundedAction ρ hρ) (P t) (P s) (hP t).2.2.1)
    (b : ∀ t, OrthonormalBasis (Fin (Module.finrank ℂ (P t))) ℂ (P t)) :
    Orthonormal ℂ (fun a : Σ t, Fin (Module.finrank ℂ (P t)) × Fin (Module.finrank ℂ (P t)) =>
      compactConjCoefficientL2 ρ hcont (Module.finrank ℂ (P a.1))
        (b a.1 a.2.1 : E) (b a.1 a.2.2 : E)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨t, i, j⟩ ⟨s, a, c⟩
  rw [inner_compactConjCoefficientL2]
  by_cases h : s = t
  · subst s
    rw [integral_subspace_coefficients ρ hcont hρ (hP t)]
    have hd : (Module.finrank ℂ (P t) : ℂ) ≠ 0 := by
      have : Nontrivial (P t) := Submodule.nontrivial_iff_ne_bot.mpr (hP t).2.1
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := P t)).ne'
    have hs : (Real.sqrt (Module.finrank ℂ (P t) : ℝ) : ℂ) *
        (Real.sqrt (Module.finrank ℂ (P t) : ℝ) : ℂ) = Module.finrank ℂ (P t) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Module.finrank ℂ (P t)))
    rw [hs, ← mul_assoc, mul_div_cancel₀ _ hd]
    simp only [orthonormal_iff_ite.mp (b t).orthonormal, Sigma.mk.injEq, true_and,
      heq_eq_eq, Prod.mk.injEq]
    by_cases hi : i = a <;> by_cases hj : j = c <;> simp [hi, hj, eq_comm]
  · rw [integral_mul_inner_eq_zero_of_not_unitarilyEquivalent ρ hρ hcont (hP s) (hP t)
      (hne h) (b s c) (b s a) (b t j) (b t i), mul_zero]
    exact (ite_eq_right (fun he => h (congrArg Sigma.fst he).symm)).symm

end Langlands.Archimedean
