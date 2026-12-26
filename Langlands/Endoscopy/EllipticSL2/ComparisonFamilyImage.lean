import Langlands.Endoscopy.EllipticSL2.TraceCharacterImage
import Langlands.Endoscopy.EllipticSL2.CharacterOrbits

/-! # Geometric image for independently specified genuine and auxiliary functions -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

open RealSheets

universe u

/-- Simultaneous geometric comparison over the reals in character coordinates. -/
def RealComparisonFamilyImage : Prop :=
  ∀ [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
    (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (ι : Type u) (d : ι → ℝ)
    [∀ i, Fact (¬ IsSquare (d i))] [∀ i, MeasurableSpace (Torus (d i))]
    [∀ i, BorelSpace (Torus (d i))] (dt : ∀ i, Measure (Torus (d i)))
    [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ) (f₀ : groupTests)
    (φ : ∀ i, genuineSpace (d i))
    (A : ∀ i, ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom),
    (∀ i, Continuous (φ i).val) → (∀ i ρ, Continuous (A i ρ).val) →
    ((∃ f : groupTests, SameRealRegularIntegrals μ f f₀ ∧
      ∀ i (v : ℝˣ), v ∉ normSubgroup (d i) → ∀ m : RegularMeasures (d i) v,
        (∀ z hz, CompatibleOrbits μ (dt i) (m z hz)) →
        TransfersComparisonFamily f.val AbsoluteValue.abs (realLambda (a i)) (t i) m (φ i) (A i)) ↔
     ∃! c, RealTransferCoefficients d a t c ∧ ∀ i,
       HasCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i) (φ i) (A i) (c i))

section Padic

variable {p : ℕ} [Fact p.Prime]

private local instance comparisonFamilyTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance comparisonFamilyValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance comparisonFamilyLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance comparisonFamilyCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance comparisonFamilyProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000 in
/-- Simultaneous geometric comparison over a p-adic field in character coordinates. -/
def PadicComparisonFamilyImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p)
    [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
    (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure] (ι : Type u) (d : ι → F.Carrier)
    [∀ i, Fact (¬ IsSquare (d i))] [∀ i, MeasurableSpace (Torus (d i))]
    [∀ i, BorelSpace (Torus (d i))] (dt : ∀ i, Measure (Torus (d i)))
    [∀ i, (dt i).IsHaarMeasure] (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)
    (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (φ : ∀ i, genuineSpace (d i))
    (A : ∀ i, ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom),
    (∀ i, Continuous (φ i).val) → (∀ i ρ, Continuous (A i ρ).val) →
    ((∃ f : SchwartzBruhat (SL(2, F.Carrier)), SameRegularStableIntegrals μ f f₀ ∧
      ∀ i (v : F.Carrierˣ), v ∉ normSubgroup (d i) → ∀ m : RegularMeasures (d i) v,
        (∀ z hz, CompatibleOrbits μ (dt i) (m z hz)) →
        TransfersComparisonFamily f (residueNormalizedAbsoluteValue F.Carrier)
          (padicLambda (d i) (ψ i)) (t i) m (φ i) (A i)) ↔
     ∃! c, PadicTransferCoefficients d ψ t c ∧ ∀ i,
       HasCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i) (φ i) (A i) (c i))

end Padic

/-- Exact joint image of regular orbital matching on covers and auxiliary extensions. -/
def ComparisonFamilyImageStatement : Prop :=
  RealComparisonFamilyImage.{u} ∧ PadicComparisonFamilyImage.{u}

end Langlands.Endoscopy.EllipticSL2
