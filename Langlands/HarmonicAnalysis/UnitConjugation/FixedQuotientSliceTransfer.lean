import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.Distribution.PrincipalOrbitIntegrals
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging

/-! # Orbital integral descent with fixed quotient measures -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] [IsTopologicalRing A]
  (B : Subalgebra F A) [IsTopologicalRing B] (U : Set B)
  (S : Subgroup Aˣ) (T : Subgroup Bˣ)
  [MeasurableSpace (LeftQuotient S)] [MeasurableSpace (LeftQuotient T)]

/-- On the slice, one descended test compares the integrals of an ambient test along all
pairs of orbit maps on the fixed quotients. Each pair is required to give conjugation of
the slice point on representatives. Integrability of slice orbital tests implies ambient
integrability and equality with the descended orbital integral. -/
def FixedQuotientSliceTransferStatement {F : Type u} [Field F] {A : Type v} [Ring A]
    [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
    (B : Subalgebra F A) [IsTopologicalRing B] (U : Set B)
    (S : Subgroup Aˣ) (T : Subgroup Bˣ)
    [MeasurableSpace (LeftQuotient S)] [MeasurableSpace (LeftQuotient T)]
    [T2Space A] [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
    [MeasurableSpace Bˣ] [BorelSpace Bˣ]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
    [BorelSpace (LeftQuotient S)] [BorelSpace (LeftQuotient T)]
    (νG : Measure (LeftQuotient S)) (νB : Measure (LeftQuotient T)) : Prop :=
  ∀ f : SchwartzBruhat A, ∃ b : SchwartzBruhat B,
    ∀ (y : U) (p : LeftQuotient S → A) (q : LeftQuotient T → B),
      (∀ g : Aˣ, p (leftQuotientMap S g) = conjugationHomeomorph g⁻¹ (y.val : A)) →
      (∀ h : Bˣ, q (leftQuotientMap T h) = conjugationHomeomorph h⁻¹ y.val) →
      (∀ c : SchwartzBruhat B, Integrable (c ∘ q) νB) →
      Integrable (f ∘ p) νG ∧ (∫ g, f (p g) ∂νG) = ∫ h, b (q h) ∂νB

variable [T2Space A] [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace T] [BorelSpace T]
  [BorelSpace (LeftQuotient S)] [BorelSpace (LeftQuotient T)]

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)

/-- A principal test pushforward and compatible quotient measures with the same pushed
stabilizer Haar measure give simultaneous orbital integral descent along the slice. -/
theorem fixedQuotientSliceTransfer_of_principalAveraging
    (hU : IsClopen U) (hΩ : IsClopen Ω)
    (hInv : ∀ (h : Bˣ) (y : B), y ∈ U → conjugationHomeomorph h y ∈ U)
    (hS : IsClosed (S : Set Aˣ)) (hT : IsClosed (T : Set Bˣ))
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    (μB : Measure Bˣ) [μB.IsHaarMeasure]
    (μS : Measure S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant] [μS.Regular]
    (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (νG : Measure (LeftQuotient S)) (νB : Measure (LeftQuotient T))
    (hνG : IsCompatible S μG μS νG) (hνB : IsCompatible T μB μT νB)
    (hMeasure : μS.map Subtype.val = μT.map (fun t : T => Units.map B.val.toMonoidHom t.val))
    (P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ] SchwartzBruhat Ω) (hSurj : Surjective P)
    (hP : ∀ a (g : Aˣ) (y : U), P a (sliceConjugationToSaturation B U (g, y)) =
      ∫ h, a (g * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ y) ∂μB) :
    FixedQuotientSliceTransferStatement B U S T νG νB := by
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction S hS μS
  intro f
  obtain ⟨a, ha⟩ := hSurj (SchwartzBruhat.restrictClosed hΩ.1 f)
  let b := Distribution.partialApplyFst (Distribution.ofMeasure μG) a
  refine ⟨SchwartzBruhat.extendZero hU.2 b, fun y p q hp hq hconv => ?_⟩
  have hqU (z : LeftQuotient T) : q z ∈ U := by
    obtain ⟨h, rfl⟩ := (leftQuotient_isOpenQuotientMap T).surjective z
    rw [hq]
    exact hInv _ y.val y.property
  let ξ (z : LeftQuotient T) : U := ⟨q z, hqU z⟩
  have hξ (h : Bˣ) : ξ (leftQuotientMap T h) = conjugationHomeomorphOn U hInv h⁻¹ y :=
    Subtype.ext (hq h)
  have hξconv (c : SchwartzBruhat U) : Integrable (fun z => c (ξ z)) νB := by
    convert hconv (SchwartzBruhat.extendZero hU.2 c) using 1
    funext z
    exact (SchwartzBruhat.extendZero_apply_subtype hU.2 c (ξ z)).symm
  have hpCont : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap S).isQuotientMap.continuous_iff.mpr
    rw [show p ∘ leftQuotientMap S = fun g => conjugationHomeomorph g⁻¹ (y.val : A) from funext hp]
    exact (Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val
  have hFiber (g : Aˣ) : f (p (leftQuotientMap S g)) =
      ∫ h, a (g⁻¹ * Units.map B.val.toMonoidHom h, ξ (leftQuotientMap T h)) ∂μB := by
    simp_rw [hξ]
    rw [← hP, ha, SchwartzBruhat.restrictClosed_apply, hp]
    rfl
  obtain ⟨hi, he⟩ := SchwartzBruhat.principalOrbitIntegral_eq
    (Units.map B.val.toMonoidHom) (continuous_subtype_val.units_map B.val.toMonoidHom)
    hS hT hνG hνB hMeasure hρ ξ hξconv a (f ∘ p) (f.continuous.comp hpCont).measurable hFiber
  refine ⟨hi, he.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))⟩
  exact (SchwartzBruhat.extendZero_apply_subtype hU.2 b (ξ z)).symm

end Langlands.HarmonicAnalysis.UnitConjugation
