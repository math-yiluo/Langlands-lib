import Langlands.Representation.NormalizedIntertwining.WeylRadicalMeasures

/-! # The weak intertwining integral in inversion coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear MeasureTheory Plancherel

universe uF uV

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {B : BlockShape n}
  {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}

/-- In the source model, evaluate the section at the forward radical translate of `g`. -/
def inversionCoordinateIntegrand (σ : Equiv.Perm (Fin B.length)) (f : induced T B π s)
    (g : GeneralLinear n F.Carrier) (x : InversionCoordinates B σ → F.Carrier) :
    BlockTensor T B π :=
  inducedEval f (forwardRadicalPoint B σ x * g)

variable [MeasurableSpace F.Carrier]

/-- The quotient point map is measurable for the Borel structures used in the
intertwining integral. -/
theorem measurable_inversionQuotientPoint (hF : letI := T.topology; BorelSpace F.Carrier)
    (σ : Equiv.Perm (Fin B.length)) :
    letI := T.topology
    letI : MeasurableSpace (StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    Measurable (inversionQuotientPoint (F := F) B σ) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.secondCountableTopology
  let : BorelSpace F.Carrier := hF
  let : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
  let : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
  let Q := StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)
  let : MeasurableSpace Q := borel _
  let : BorelSpace Q := ⟨rfl⟩
  have hq : Continuous (Induction.quotientMap ((B.unipotentSubgroup F.Carrier).subgroupOf
      (targetRadical F B σ))) := continuous_quotient_mk'
  exact hq.measurable.comp (measurable_forwardRadicalPoint B σ).subtype_mk

set_option maxHeartbeats 600000 in
/-- The same representing vector gives the weak integral on the scalar inversion
coordinates with the product measure. -/
theorem hasIntegral_inversionCoordinates (hF : letI := T.topology; BorelSpace F.Carrier)
    {μ : Measure F.Carrier} {σ : Equiv.Perm (Fin B.length)}
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (f : induced T B π s)
    (g : GeneralLinear n F.Carrier) :
    letI := T.topology
    letI := isTopologicalRing T
    let ρ : Representation ℂ (B.leviSubgroup F.Carrier) (BlockTensor T B π) :=
      (embeddedInducing T B π s).representation
    HarmonicAnalysis.SmoothWeakIntegral.HasIntegral ρ
      (Measure.pi fun _ : InversionCoordinates B σ => μ) (inversionCoordinateIntegrand σ f g)
      ((PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
        (inducedEval (A f) (weylRepresentative B σ * g))) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearNonarchimedean n
  let Q := StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)
  let : MeasurableSpace Q := borel _
  intro ρ ℓ
  let φ : Q → ℂ := fun q => ℓ.val (StandardIntertwining.integrand
    B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetRadical F B σ) (embeddedInducing T B π s) g (toLeviTwisted f) q)
  have h : Integrable φ (inversionMeasure T B μ σ) ∧
      (∫ q, φ q ∂inversionMeasure T B μ σ) =
        ℓ.val ((PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
          (inducedEval (A f) (weylRepresentative B σ * g))) := hA f g ℓ
  have hq := (measurable_inversionQuotientPoint (B := B) hF σ).aemeasurable
      (μ := Measure.pi fun _ : InversionCoordinates B σ => μ)
  have hφ : φ ∘ inversionQuotientPoint B σ = fun x =>
      ℓ.val (inversionCoordinateIntegrand σ f g x) := rfl
  have hm := (integrable_map_measure h.1.aestronglyMeasurable hq).mp h.1
  have hi := integral_map hq h.1.aestronglyMeasurable
  rw [hφ] at hm
  exact ⟨hm, hi.symm.trans h.2⟩

end Langlands.NormalizedIntertwining
