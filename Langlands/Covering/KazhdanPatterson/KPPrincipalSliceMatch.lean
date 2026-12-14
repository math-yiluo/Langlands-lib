import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures
import Langlands.HarmonicAnalysis.UnitConjugation.FixedQuotientSliceTransfer
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure
import Langlands.HarmonicAnalysis.Distribution.HaarTensorFactorization

/-! # Simultaneous orbital matching in both directions along a conjugation slice -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration Set _root_.Topology
open HarmonicAnalysis UnitConjugation UnitConjugation.IdempotentCentralizer

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Subalgebra F A} [IsTopologicalRing B] {U : Set B}
  [T2Space A] [LocallyCompactSpace Aˣ] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- The two tests agree on the saturation and the slice respectively with the
two averages of one product test. -/
def KPPrincipalSliceMatch (U : Set B) (μG : Measure Aˣ) [μG.IsHaarMeasure] (μB : Measure Bˣ)
    (f : SchwartzBruhat A) (b : SchwartzBruhat B) : Prop :=
  ∃ (hInv : ∀ (h : Bˣ) (y : B), y ∈ U → conjugationHomeomorph h y ∈ U)
    (a : SchwartzBruhat (Aˣ × U)),
    (∀ (g : Aˣ) (y : U), f (conjugationHomeomorph g y.val.val) =
      ∫ h, a (g * Units.map B.val.toMonoidHom h, conjugationHomeomorphOn U hInv h⁻¹ y) ∂μB) ∧
    ∀ y : U, b y.val = Distribution.partialApplyFst (Distribution.ofMeasure μG) a y

local notation "Ω" => conjugationSaturation (Subtype.val '' U : Set A)

/-- The slice relation projects onto both test spaces. The newly produced tests
can be supported in the corresponding clopen regions. -/
theorem kpPrincipalSliceMatch_both [TotallyDisconnectedSpace Aˣ]
    [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
    (hB : IsClosed (B : Set A)) (hU : IsClopen U) (hΩ : IsClopen Ω)
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hTransport : ∀ (g : Aˣ) (x y : B), x ∈ U → y ∈ U →
      conjugationHomeomorph g x.val = y.val → (g : A) ∈ B)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (μB : Measure Bˣ) [μB.IsHaarMeasure] :
    (∀ f : SchwartzBruhat A, ∃ b : SchwartzBruhat B, Function.support (b : B → ℂ) ⊆ U ∧
      KPPrincipalSliceMatch U μG μB f b) ∧
    (∀ b : SchwartzBruhat B, ∃ f : SchwartzBruhat A, Function.support (f : A → ℂ) ⊆ Ω ∧
      KPPrincipalSliceMatch U μG μB f b) := by
  obtain ⟨P, hP, hAvg⟩ := exists_lieSlicePrincipalAveraging B U hB hOpen hInv hTransport μB
  constructor
  · intro f
    obtain ⟨a, ha⟩ := hP (SchwartzBruhat.restrictClosed hΩ.1 f)
    let c := Distribution.partialApplyFst (Distribution.ofMeasure μG) a
    refine ⟨SchwartzBruhat.extendZero hU.2 c, SchwartzBruhat.support_extendZero_subset _ _,
      hInv, a, fun g y => ?_, SchwartzBruhat.extendZero_apply_subtype hU.2 c⟩
    rw [← hAvg, ha]
    rfl
  · intro b
    obtain ⟨K, hKc, hK, h1, _⟩ := HarmonicAnalysis.exists_compact_clopen
      (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : Aˣ))
    let φ := Hecke.TestFunction.characteristic hK hKc
    have hφ : Distribution.ofMeasure μG φ ≠ 0 :=
      Distribution.RenardHaar.ofMeasure_characteristic_ne_zero μG hK hKc ⟨1, h1⟩
    let ψ := (Distribution.ofMeasure μG φ)⁻¹ • φ
    have hψ : Distribution.ofMeasure μG ψ = 1 := by
      unfold ψ
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφ]
    let a := SchwartzBruhat.tensor ψ (SchwartzBruhat.restrictClosed hU.1 b)
    refine ⟨SchwartzBruhat.extendZero hΩ.2 (P a), SchwartzBruhat.support_extendZero_subset _ _,
      hInv, a, fun g y => ?_, fun y => ?_⟩
    · exact (SchwartzBruhat.extendZero_apply_subtype hΩ.2 (P a)
        (sliceConjugationToSaturation B U (g, y))).trans (hAvg a g y)
    · rw [show a = SchwartzBruhat.tensor ψ _ from rfl, Distribution.partialApplyFst_tensor,
        hψ, one_smul, SchwartzBruhat.restrictClosed_apply]

variable [SecondCountableTopology Aˣ] [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
  {μG : Measure Aˣ} [μG.IsHaarMeasure] [μG.IsInvInvariant] {μB : Measure Bˣ} [μB.IsHaarMeasure]

/-- The same test pair gives equal orbital integrals on every compatible pair
of quotients along the slice, with stabilizer Haar measures agreeing in the ambient group. -/
theorem KPPrincipalSliceMatch.orbital {f : SchwartzBruhat A} {b : SchwartzBruhat B}
    (h : KPPrincipalSliceMatch U μG μB f b) (hU : IsOpen U) (x : B) (hx : x ∈ U)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x.val))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x.val))]
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μS : Measure (conjugationCentralizer x.val)) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    [μS.Regular] (μT : Measure (conjugationCentralizer x)) [μT.IsHaarMeasure]
    [μT.IsMulRightInvariant] (νG : Measure (LeftQuotient (conjugationCentralizer x.val)))
    (νB : Measure (LeftQuotient (conjugationCentralizer x)))
    (hνG : IsCompatible _ μG μS νG) (hνB : IsCompatible _ μB μT νB)
    (hMeasure : μS.map Subtype.val = μT.map (fun t => Units.map B.val.toMonoidHom t.val))
    (hconv : OrbitalIntegralConverges x νB) :
    Integrable (orbitalIntegrand x.val f) νG ∧
      (∫ q, orbitalIntegrand x.val f q ∂νG) = orbitalDistribution x νB hconv b := by
  obtain ⟨hInv, a, ha, hb⟩ := h
  let S := conjugationCentralizer x.val
  let T := conjugationCentralizer x
  have hS : IsClosed (S : Set Aˣ) := isClosed_conjugationCentralizer _
  have hT : IsClosed (T : Set Bˣ) := isClosed_conjugationCentralizer _
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction S hS μS
  have hmem (z : LeftQuotient T) : orbitalPoint x z ∈ U := by
    obtain ⟨g, rfl⟩ := (leftQuotient_isOpenQuotientMap T).surjective z
    exact hInv g⁻¹ x hx
  let ξ (z : LeftQuotient T) : U := ⟨orbitalPoint x z, hmem z⟩
  have hξ (c : SchwartzBruhat U) : Integrable (fun z => c (ξ z)) νB := by
    have hi := hconv (SchwartzBruhat.extendZero hU c)
    rw [orbitalIntegrand_eq_comp_orbitalPoint] at hi
    convert hi using 1
    funext z
    exact (SchwartzBruhat.extendZero_apply_subtype hU c (ξ z)).symm
  have hf : Measurable (orbitalIntegrand x.val f) := by
    rw [orbitalIntegrand_eq_comp_orbitalPoint]
    exact (f.continuous.comp (continuous_orbitalPoint _)).measurable
  obtain ⟨hi, he⟩ := SchwartzBruhat.principalOrbitIntegral_eq
    (Units.map B.val.toMonoidHom) (continuous_subtype_val.units_map B.val.toMonoidHom)
    hS hT hνG hνB hMeasure hρ ξ hξ a _ hf (fun g => ha g⁻¹ ⟨x, hx⟩)
  refine ⟨hi, he.trans ?_⟩
  change _ = ∫ q, orbitalIntegrand x b q ∂νB
  rw [orbitalIntegrand_eq_comp_orbitalPoint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hb (ξ z)).symm)

end Langlands.KazhdanPatterson
