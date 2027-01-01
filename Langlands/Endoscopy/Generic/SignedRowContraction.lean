import Langlands.Endoscopy.Generic.RowContraction
import Langlands.Endoscopy.Generic.SignedCentralizerMass
import Langlands.Endoscopy.Generic.SignedNormFiber
import Langlands.Endoscopy.Generic.TwistedIsolation
import Langlands.Endoscopy.Tempered.WhittakerProductStatement
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # Comparing two signed rows by their absolute factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace TraceFormula QuotientIntegration BaseChange
  HarmonicAnalysis.UnitConjugation Tempered.DirectProduct

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

universe h b r

set_option maxHeartbeats 1400000 in
/-- A signed exponential row and its square contraction have the raw
ordinary row multiplier for the target dimension and common rank. -/
def SignedRowContractionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E] [ProperSpace E] [CharZero E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [T2Space H] [MeasurableSpace H]
    [MulAction H T] [SMulCommClass H F T] (n : ℕ),
    let G := GeneralLinear n E
    letI : MeasurableSpace G := _root_.borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (θ : MulAut G) (ι : H →* G) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E)
      (e : OpenPartialHomeomorph T H) (U : Set T) (t : Fˣ) (d d' rank : ℕ)
      (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) (V : Set H) (δ : ℝ)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) (u : SchwartzBruhat G)
      {I : Type b} (D : TwistedTransferDatum.{0,b,r} G θ.toMonoidHom I) (N : I → G → Prop)
      (j k : I) (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T)
      (A : T → Module.End F T) (τ : ℝ) (ε : Epsilon F) (ω : DirectProduct.WhittakerData F),
      let g := fun x => ι (e x)
      let g' := fun x => ι (e (t ^ 2 • x))
      let l := dilationRadius t
      let row := fun a φ => ∑ s, D.factor a (D.rep a s) * twistedOrbitalIntegral θ.toMonoidHom
        (D.rep a s) (D.quotientMeasure (D.rep a s)) (tensorLift e P u φ)
      Continuous θ → Function.Involutive θ → Function.Injective ι → Function.Injective i →
      (∀ m, θ (ι m) = ι m) → (∀ m x, i (m • x) = (ι m).val * i x * ((ι m)⁻¹).val) →
      (∀ x ∈ e.source, (g x).val = exp (i x)) → U ⊆ e.source →
      (∀ x ∈ U, t ^ 2 • x ∈ e.source) → Module.finrank F T = d + rank →
      e.target ⊆ V → TwistedFibers ν θ ι V δ P → D.IsNormalized μ →
      IsClassSystem θ.toMonoidHom N D.rep →
      ((∀ x ∈ U, ¬ N j (g x) ∧ ¬ N k (g' x)) ∨
        ∃ v ∈ U, (i v).charpoly.Separable ∧
          (∀ y, N j y ↔ (y * θ y).val.charpoly = (g v ^ 2).val.charpoly) ∧
          (∀ y, N k y ↔ (y * θ y).val.charpoly = (g' v ^ 2).val.charpoly)) →
      (∀ x ∈ U, ∀ s s' p q,
        let y := D.rep j s
        let z := D.rep k s'
        let K := LinearMap.ker (A x)
        p⁻¹ * y * θ p = g x → q⁻¹ * z * θ q = g' x →
        (pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)).IsAddHaarMeasure ∧
        ∃ (m m' : ℝ) (R S : Pieces F), 0 < m' ∧
          SignedCentralizerMass (D.centralizerMeasure y) ι e ψ β p (A x) m ∧
          SignedCentralizerMass (D.centralizerMeasure z) ι e ψ β q (A x) m' ∧
          D.factor j y = (τ : ℂ) * (m : ℂ) * R.absolute ε ω ∧
          D.factor k z = (τ : ℂ) * (m' : ℂ) * S.absolute ε ω ∧
          S.reduced ε ω = R.reduced ε ω ∧ S.sourceLie.root = l ^ d * R.sourceLie.root ∧
          S.targetLie.root = l ^ d' * R.targetLie.root) →
      ∀ φ : SchwartzBruhat T, Function.support φ ⊆ U →
        row k (regularDilation d t φ) = (l ^ (d' + 2 * rank))⁻¹ * row j φ

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.SignedRowContractionStatement
