import Langlands.Endoscopy.Classification.BinaryRealization

/-! # A local integral comparison before transport to a packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis BinaryGL Correspondence GeneralLinear Filter _root_.Topology
open scoped Langlands.PadicField.CanonicalLocalField
universe u v w i h o a

/-- Concrete regular orbital integrals and the ordinary induced character for
small torus coordinates. No Weil direction or packet data enter this comparison. -/
def BinaryIntegralStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (H : LocalGroup.{u}) (D : Chart F H)
    (χ : QuasiCharacter F) (ha : IsAdmissible (series F χ)),
    letI : MeasurableSpace (GeneralLinear 2 F.Carrier) := borel _
    haveI : BorelSpace (GeneralLinear 2 F.Carrier) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F.Carrier 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F.Carrier 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier 2
    ∀ (μ : Measure (GeneralLinear 2 F.Carrier)) [μ.IsHaarMeasure] (Q : Orbits F D μ)
      (J : OpenSubgroup H.X), ∃ (K : OpenSubgroup H.X)
        (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity), K ≤ J ∧
      ∀ᶠ t : F.Carrierˣ in comap Units.val (𝓝 (0 : F.Carrier)),
        ∃ f, Regular F Q f (H.torusAverage K hk hle (D.units F t)) ∧
          (2 : ℂ) * Character.distribution μ (series F χ) ha f = (χ t : ℂ) + (χ t : ℂ)⁻¹

/-- Transport the small-coordinate integral comparison through the pinned
extension, geometric reciprocity and the split binary group coordinates. -/
def BinaryReductionStatement : Prop :=
  BinaryIntegralStatement.{u} → BinaryRealizationStatement.{u,v,w,i,h,o,a}

end Langlands.Endoscopy.Classification
