import Langlands.Stabilization.Ordinary.Spectral.CentralCoinvariants
import Langlands.Stabilization.Ordinary.Spectral.OrbitalPeriodization

/-! # Descending orbital periodization in the input variable -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open scoped ENNReal

namespace Langlands.Stabilization.Ordinary.Spectral

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {B : Type*} [AddCommGroup B] {D : HeightChart M B} {Q : Type*} {q : B → Q}
  {ι : Type*} {O : OrbitalChart D ι} {Z : Subgroup M} [SMul Z ι]
  (H : OrbitalTranslation O Z)

include H in
theorem OrbitalTranslation.eval_mul (a : cosetClasses O q) (z w : Z) (i : ι) :
    O.almost.eval ((z * w) • i) a.val = O.almost.eval (z • w • i) a.val := by
  obtain ⟨φ, rfl⟩ := cosetClassOf_surjective O q a
  have ht : O.ht ((z * w) • i) = O.ht (z • w • i) := by
    simp only [H.height, Subgroup.coe_mul, ofMul_mul, map_add]
    abel
  change O.value ((z * w) • i) (D.slice (O.ht ((z * w) • i)) φ.val) =
    O.value (z • w • i) (D.slice (O.ht (z • w • i)) φ.val)
  rw [ht]
  generalize D.slice (O.ht (z • w • i)) φ.val = f
  have h : TestFunction.leftTranslate (z * w).val
      (TestFunction.leftTranslate (z * w).val⁻¹ f) = f := by
    rw [← TestFunction.leftTranslate_mul, mul_inv_cancel, TestFunction.leftTranslate_one]
  conv_lhs => rw [← h, H.value]
  conv_rhs => rw [← h, Subgroup.coe_mul, TestFunction.leftTranslate_mul, H.value, H.value]
  rfl

variable [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]
  (ω : SmoothUnitaryCharacter Z)
  (hD : ∀ b : B, IsCompact ((Z : Set M) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))
  (hq : IsHeightProjection D Z q) (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set M)) (hc : Z ≤ Subgroup.center M)

theorem orbitalPeriodization_translate (z : Z) {a b : cosetClasses O q}
    (hab : ∀ i, O.almost.eval (z • i) b.val = O.almost.eval i a.val) :
    orbitalPeriodization ω hD hq dz hZ hc H b =
      (ω z : ℂ) • orbitalPeriodization ω hD hq dz hZ hc H a := by
  apply (orbitalQuotient _).2
  intro i
  rw [map_smul, smul_eq_mul, (eval_orbitalPeriodization ω hD hq dz hZ hc H b i).2,
    (eval_orbitalPeriodization ω hD hq dz hZ hc H a i).2, ← integral_const_mul,
    ← integral_mul_left_eq_self (fun w : Z => (ω w : ℂ) * O.almost.eval (w • i) b.val) z]
  apply integral_congr_ae
  filter_upwards with w
  rw [H.eval_mul, hab, ω.complex_mul, mul_assoc]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {C : Subgroup G} [C.Normal] [MeasurableSpace C] [BorelSpace C]
  (χ : SmoothUnitaryCharacter C) (dc : Measure C) [dc.IsHaarMeasure]
  (hC : IsClosed (C : Set G)) (hcentral : C ≤ Subgroup.center G)
  (r : C → Z) (hr : ∀ c, ω (r c) = χ c)
  (A : SchwartzBruhat G →ₗ[ℂ] cosetClasses O q)
  (hA : ∀ (c : C) f i, O.almost.eval (r c • i) (A (TestFunction.leftTranslate c.val f)).val =
    O.almost.eval i (A f).val)

/-- Apply the ordinary operator on a compact lift and average its orbital
values. The result depends only on the central test. -/
def descendOrbital : CentralCharacterTest C χ →ₗ[ℂ] (centralTests O Z ω.toMonoidHom).Q :=
  descendCentral hC hcentral χ dc ((orbitalPeriodization ω hD hq dz hZ hc H).comp A)
    (fun c f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hr c]
      exact orbitalPeriodization_translate H ω hD hq dz hZ hc (r c) (hA c f))

theorem descendOrbital_average (f : SchwartzBruhat G) :
    descendOrbital H ω hD hq dz hZ hc χ dc hC hcentral r hr A hA
      (CentralCharacterTest.average χ dc hC hcentral f) =
        orbitalPeriodization ω hD hq dz hZ hc H (A f) := by
  rw [descendOrbital, descendCentral_average, LinearMap.comp_apply]

theorem eval_descendOrbital {f : SchwartzBruhat G} {F : CentralCharacterTest C χ}
    (hf : CentralCharacterTest.average χ dc hC hcentral f = F) (i : ι) :
    (centralTests O Z ω.toMonoidHom).eval i
      (descendOrbital H ω hD hq dz hZ hc χ dc hC hcentral r hr A hA F) =
      ∫ z : Z, (ω z : ℂ) * O.almost.eval (z • i) (A f).val ∂dz := by
  rw [← hf, descendOrbital_average]
  exact (eval_orbitalPeriodization ω hD hq dz hZ hc H (A f) i).2

/-- Common rescaling of the Haar measures on the two copies of the center
does not change the descended operator. -/
theorem descendOrbital_rescale (dz' : Measure Z) [dz'.IsHaarMeasure]
    (dc' : Measure C) [dc'.IsHaarMeasure] (t : ℝ≥0∞) (hz : dz' = t • dz) (hc' : dc' = t • dc) :
    descendOrbital H ω hD hq dz hZ hc χ dc hC hcentral r hr A hA =
      descendOrbital H ω hD hq dz' hZ hc χ dc' hC hcentral r hr A hA := by
  apply LinearMap.ext
  intro F
  obtain ⟨f, rfl⟩ := average_surjective hC hcentral χ dc' F
  have e : CentralCharacterTest.average χ dc' hC hcentral f =
      (t.toReal : ℂ) • CentralCharacterTest.average χ dc hC hcentral f := by
    apply Subtype.ext
    funext x
    change _ = (t.toReal : ℂ) * CentralCharacterTest.average χ dc hC hcentral f x
    rw [CentralCharacterTest.average_apply, CentralCharacterTest.average_apply, hc',
      integral_smul_measure, Complex.real_smul]
  rw [descendOrbital_average H ω hD hq dz' hZ hc χ dc' hC hcentral r hr A hA,
    e, map_smul, descendOrbital_average]
  apply (orbitalQuotient _).2
  intro i
  rw [map_smul, smul_eq_mul, (eval_orbitalPeriodization ω hD hq dz hZ hc H (A f) i).2,
    (eval_orbitalPeriodization ω hD hq dz' hZ hc H (A f) i).2, hz, integral_smul_measure,
    Complex.real_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L] {D' : HeightChart M L} {P : OrbitalChart D' ι}

theorem rapid_descendOrbital (H : OrbitalTranslation P Z)
    (hD' : ∀ b : L, IsCompact ((Z : Set M) ∩ (fun g => D'.linear (Additive.ofMul g)) ⁻¹' {b}))
    (A : SchwartzBruhat G →ₗ[ℂ] cosetClasses P (QuotientAddGroup.mk' (centralPeriods D' Z)))
    (hA : ∀ (c : C) f i, P.almost.eval (r c • i) (A (TestFunction.leftTranslate c.val f)).val =
      P.almost.eval i (A f).val)
    {s : (L ⧸ centralPeriods D' Z) → L}
    (hs : Function.RightInverse s (QuotientAddGroup.mk' (centralPeriods D' Z)))
    {temp : Set (P.compact.Q →ₗ[ℂ] ℂ)}
    (ha : ∀ f, (A f).val ∈ heightClasses P (AddEquiv.refl L) temp)
    {T : P.compact.Q →ₗ[ℂ] ℂ} (ht : T ∈ matchingForms P Z ω.toMonoidHom temp)
    (F : CentralCharacterTest C χ) :
    centralClassCoefficient P s T (descendOrbital H ω hD' (isHeightProjection_mk D' Z)
      dz hZ hc χ dc hC hcentral r hr A hA F) ∈ rapidSequences (L ⧸ centralPeriods D' Z) := by
  obtain ⟨f, rfl⟩ := average_surjective hC hcentral χ dc F
  rw [descendOrbital_average]
  exact rapid_orbitalPeriodization ω dz hZ hc H hD' hs (ha f) ht

end Langlands.Stabilization.Ordinary.Spectral
