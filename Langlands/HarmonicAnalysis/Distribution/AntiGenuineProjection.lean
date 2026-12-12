import Langlands.Analysis.FiniteCharacterAverage
import Langlands.HarmonicAnalysis.Distribution.ConjugationSpan

/-! # The anti-genuine projection of Schwartz–Bruhat functions -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Function

variable {A E : Type*} [Group A] [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E]
  (ι : A →* E) (ε : A →* ℂˣ)

/-- Inverse character covariance for left translation by the coefficient group. -/
def IsAntiGenuine (f : E → ℂ) : Prop :=
  ∀ (a : A) (x : E), f (ι a * x) = (((ε a)⁻¹ : ℂˣ) : ℂ) * f x

variable [Fintype A]

/-- Character-weighted averaging on compactly supported locally constant tests. -/
def antiGenuineProjection : SchwartzBruhat E →ₗ[ℂ] SchwartzBruhat E :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (ε a : ℂ) •
    (Hecke.TestFunction.pullback (Homeomorph.mulLeft (ι a))).toLinearMap

theorem antiGenuineProjection_apply (f : SchwartzBruhat E) (x : E) :
    antiGenuineProjection ι ε f x =
      (Fintype.card A : ℂ)⁻¹ * ∑ a : A, (ε a : ℂ) * f (ι a * x) := by
  let ev : SchwartzBruhat E →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule E).subtype
  change ev (antiGenuineProjection ι ε f) = _
  simp only [antiGenuineProjection, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, smul_eq_mul]
  rfl

private theorem antiGenuineProjection_eq_finiteCharacterAverage (f : SchwartzBruhat E) (x : E) :
    antiGenuineProjection ι ε f x =
      Analysis.finiteCharacterAverage ι ε ⟨f, f.continuous⟩ x := by
  rw [antiGenuineProjection_apply, Analysis.finiteCharacterAverage_apply]
  rfl

theorem isAntiGenuine_antiGenuineProjection (f : SchwartzBruhat E) :
    IsAntiGenuine ι ε (antiGenuineProjection ι ε f) := by
  intro a x
  simpa only [antiGenuineProjection_eq_finiteCharacterAverage, Units.val_inv_eq_inv_val] using
    Analysis.finiteCharacterAverage_covariant ι ε ⟨f, f.continuous⟩ a x

theorem antiGenuineProjection_eq_self {f : SchwartzBruhat E} (hf : IsAntiGenuine ι ε f) :
    antiGenuineProjection ι ε f = f := by
  ext x
  rw [antiGenuineProjection_eq_finiteCharacterAverage]
  apply Analysis.finiteCharacterAverage_apply_of_terms_eq
  intro a
  change (ε a : ℂ) * f (ι a * x) = f x
  rw [hf, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- If the coefficient group is central, the projection commutes with every conjugation. -/
theorem antiGenuineProjection_pullback_conjugation (hι : ι.range ≤ Subgroup.center E)
    (y : E) (f : SchwartzBruhat E) :
    antiGenuineProjection ι ε (Hecke.TestFunction.pullback (conjugationHomeomorph y) f) =
      Hecke.TestFunction.pullback (conjugationHomeomorph y) (antiGenuineProjection ι ε f) := by
  ext x
  simp only [antiGenuineProjection_apply, Hecke.TestFunction.pullback_apply,
    conjugationHomeomorph_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have ha := Subgroup.mem_center_iff.mp (hι (show ι a ∈ ι.range from ⟨a, rfl⟩)) y
  rw [← mul_assoc y (ι a) x, ha, mul_assoc (ι a) y x, mul_assoc (ι a) (y * x) y⁻¹]

/-- On anti-genuine tests, the span of anti-genuine conjugation differences is detected by
ordinary conjugation-invariant distributions. -/
theorem mem_conjugationDifferenceSpan_antiGenuine_iff (hι : ι.range ≤ Subgroup.center E)
    (f : SchwartzBruhat E) (hf : IsAntiGenuine ι ε f) :
    (f : E → ℂ) ∈ conjugationDifferenceSpan (fun h => IsAntiGenuine ι ε h) ↔
      ∀ T : Distribution E, IsConjugationInvariant T → T f = 0 := by
  rw [mem_conjugationDifferenceSpan_iff]
  constructor
  · intro h T hT
    exact h T (fun h y _ => (isConjugationInvariant_iff T).mp hT y⁻¹ h)
  · intro h T hT
    let U : Distribution E := T.comp (antiGenuineProjection ι ε)
    have hU : IsConjugationInvariant U := by
      rw [isConjugationInvariant_iff]
      intro y g
      change T (antiGenuineProjection ι ε (Hecke.TestFunction.pullback
        (conjugationHomeomorph y) g)) = T (antiGenuineProjection ι ε g)
      rw [antiGenuineProjection_pullback_conjugation ι ε hι]
      simpa only [inv_inv] using
        hT (antiGenuineProjection ι ε g) y⁻¹ (isAntiGenuine_antiGenuineProjection ι ε g)
    have hz := h U hU
    change T (antiGenuineProjection ι ε f) = 0 at hz
    simpa only [antiGenuineProjection_eq_self ι ε hf] using hz

end Langlands.HarmonicAnalysis.Distribution
