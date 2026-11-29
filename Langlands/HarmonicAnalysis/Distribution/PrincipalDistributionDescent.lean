import Langlands.HarmonicAnalysis.Distribution.HaarTensorFactorization
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Descent of invariant distributions through principal fiber integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Function MeasureTheory
open Langlands.Hecke.TestFunction (pullback pullback_apply)

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  {X : Type z} [TopologicalSpace X]

/-- Pulling a `G`-invariant distribution back through the principal fiber average gives
integration in the `G` variable tensored with an `H`-invariant distribution. -/
theorem exists_principalDescendedDistribution (j : H →* G)
    (α : G → X ≃ₜ X) (β : H → Y ≃ₜ Y) (hMul : ∀ a b y, β (a * b) y = β a (β b y))
    (π : G × Y → X) (hπ : Surjective π)
    (hLeft : ∀ k g y, π (k * g, y) = α k (π (g, y)))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure H) [μH.IsMulRightInvariant]
    (P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X)
    (hP : ∀ a (g : G) (y : Y), P a (π (g, y)) = ∫ h, a (g * j h, β h⁻¹ y) ∂μH)
    (D : Distribution X) (hD : ∀ k, pushforward (α k) D = D) :
    ∃ R : Distribution Y, (∀ h, pushforward (β h) R = R) ∧
      ∀ a, D (P a) = R (partialApplyFst (ofMeasure μG) a) := by
  let L := D.comp P
  have hL : IsLeftInvariantInFirstFactor L := by
    intro k
    ext a
    let e := (Homeomorph.mulLeft k).prodCongr (Homeomorph.refl Y)
    have hEq : P (pullback e a) = pullback (α k) (P a) := by
      apply Hecke.TestFunction.ext
      intro x
      obtain ⟨⟨g, y⟩, rfl⟩ := hπ x
      rw [hP, pullback_apply, ← hLeft, hP]
      congr 1
      funext h
      change a (k * (g * j h), β h⁻¹ y) = a (k * g * j h, β h⁻¹ y)
      rw [mul_assoc]
    change D (P (pullback e a)) = D (P a)
    rw [hEq, ← pushforward_apply, hD]
  obtain ⟨R, hR, -⟩ := haarTensorFactorization μG L hL
  have hRight (h : H) : pushforward ((Homeomorph.mulRight (j h)).prodCongr (β h⁻¹)) L = L := by
    let e := (Homeomorph.mulRight (j h)).prodCongr (β h⁻¹)
    ext a
    have hEq : P (pullback e a) = P a := by
      apply Hecke.TestFunction.ext
      intro x
      obtain ⟨⟨g, y⟩, rfl⟩ := hπ x
      rw [hP, hP]
      calc
        _ = ∫ t, a (g * j (t * h), β (t * h)⁻¹ y) ∂μH := by
          congr 1
          funext t
          change a (g * j t * j h, β h⁻¹ (β t⁻¹ y)) = a (g * j (t * h), β (t * h)⁻¹ y)
          rw [map_mul, ← mul_assoc, mul_inv_rev, hMul]
        _ = _ := integral_mul_right_eq_self (fun t => a (g * j t, β t⁻¹ y)) h
    change D (P (pullback e a)) = D (P a)
    rw [hEq]
  refine ⟨R, fun h => ?_, fun a => ?_⟩
  · simpa only [inv_inv] using pushforward_eq_of_haarTensor_symmetry μG hR (j h⁻¹) (β h⁻¹⁻¹)
      (hRight h⁻¹)
  · change L a = _
    rw [hR]
    exact (TensorProductProof.fubini G Y (ofMeasure μG) R a).2

/-- The distribution descent formula for a supplied test map given by principal averaging. -/
def PrincipalDistributionDescentStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (Y : Type w) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (X : Type z) [TopologicalSpace X]
    (j : H →* G) (α : G → X ≃ₜ X) (β : H → Y ≃ₜ Y),
    (∀ a b y, β (a * b) y = β a (β b y)) →
    ∀ (π : G × Y → X), Surjective π → (∀ k g y, π (k * g, y) = α k (π (g, y))) →
    ∀ (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
      (μH : Measure H) [μH.IsMulRightInvariant]
      (P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X),
      (∀ a (g : G) (y : Y), P a (π (g, y)) = ∫ h, a (g * j h, β h⁻¹ y) ∂μH) →
      ∀ D : Distribution X, (∀ k, pushforward (α k) D = D) →
        ∃ R : Distribution Y, (∀ h, pushforward (β h) R = R) ∧
          ∀ a, D (P a) = R (partialApplyFst (ofMeasure μG) a)

theorem principalDistributionDescent : PrincipalDistributionDescentStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ Y _ _ _ _ X _ j α β hMul π hπ hLeft μG _ _ μH _ P hP D hD
  exact exists_principalDescendedDistribution j α β hMul π hπ hLeft μG μH P hP D hD

end Langlands.HarmonicAnalysis.Distribution
