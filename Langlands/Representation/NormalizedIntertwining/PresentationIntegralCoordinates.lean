import Langlands.Representation.NormalizedIntertwining.InversionCoordinateComparison
import Langlands.Group.GL.BlockUnipotentCoordinates
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.Representation.NormalizedIntertwining.InversionLeviAction

/-!
# Intertwining integrals in product coordinates

The quotient measure defining the standard integral is a pushforward from
matrix coordinates. Pulling back the scalar tests expresses the integral
over the product of those coordinates.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel MeasureTheory

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {T : F.TopologicalData} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 800000 in
/-- A standard intertwining integral satisfies the same weak integral identity
when evaluated over the product coordinates of its target-side inversions. -/
theorem IsIntertwiningIntegral.hasIntegral_coordinates [MeasurableSpace F.Carrier]
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    {μ : Measure F.Carrier} {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) :
    letI := T.topology
    ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
      SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
        (Measure.pi fun _ : InversionCoordinates B σ => μ)
        (fun x => inducedEval (π := π) (s := s) f
          ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g))
        ((PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
          (inducedEval (π := permutedBlocks σ π) (s := permutedParameter σ s) (A f) g)) := by
  let := T.topology
  let := hBorel
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let := T.secondCountableTopology
  let U' := targetRadical F B σ
  let : MeasurableSpace (StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      U') := borel _
  let : BorelSpace (StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      U') := ⟨rfl⟩
  let w := weylRepresentative (F := F) B σ
  let q := inversionQuotientPoint (F := F) B σ
  have hq : Measurable q := (continuous_inversionQuotientPoint B σ T).measurable
  intro f g ℓ
  let b := StandardIntertwining.integrand B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) U' (embeddedInducing T B π s)
    (w⁻¹ * g) (toLeviTwisted (π := π) (s := s) f)
  let μ' := Measure.pi fun _ : InversionCoordinates B σ => μ
  have hℓ := hA f (w⁻¹ * g) ℓ
  change Integrable (fun y => ℓ.val (b y)) (Measure.map q μ') ∧
    (∫ y, ℓ.val (b y) ∂Measure.map q μ') = _ at hℓ
  have hb (x : InversionCoordinates B σ → F.Carrier) :
      b (q x) = inducedEval (π := π) (s := s) f (w⁻¹ * inversionRadical B σ x * g) := by
    have he : (w⁻¹ * inversionRadical B σ x * w) * (w⁻¹ * g) =
        w⁻¹ * inversionRadical B σ x * g := by group
    change inducedEval (π := π) (s := s) f
      ((w⁻¹ * inversionRadical B σ x * w) * (w⁻¹ * g)) = _
    rw [he]
  have hcomp : (fun y => ℓ.val (b y)) ∘ q = fun x =>
      ℓ.val (inducedEval (π := π) (s := s) f (w⁻¹ * inversionRadical B σ x * g)) :=
    funext fun x => congrArg ℓ.val (hb x)
  refine ⟨?_, ?_⟩
  · have hi := hℓ.1.comp_measurable hq
    rw [hcomp] at hi
    exact hi
  · have hJ := hℓ.2
    rw [integral_map hq.aemeasurable hℓ.1.aestronglyMeasurable] at hJ
    have hg : weylRepresentative (F := F) B σ * (w⁻¹ * g) = g := by
      change w * (w⁻¹ * g) = g
      group
    simpa only [hb, hg] using hJ

end Langlands.NormalizedIntertwining
