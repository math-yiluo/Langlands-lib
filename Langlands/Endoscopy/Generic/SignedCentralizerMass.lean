import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.FieldTheory.Separable

/-! # Intrinsic local volumes of signed twisted centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis NormedSpace TraceFormula HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology
universe h

/-- The volume coefficient of a twisted centralizer in a Lie chart after
conjugation by `p`, relative to the self-dual measure of the kernel. -/
def SignedCentralizerMass {F : Type} [NontriviallyNormedField F]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [MeasurableSpace T]
    {G : Type} [Group G] [MeasurableSpace G] {H : Type h} [Group H]
    {θ : G →* G} {y : G} (M : Measure (twistedCentralizer θ y))
    (ι : H →* G) (e : T → H) (ψ : UnitaryAdditiveCharacter F)
    (β : LinearMap.BilinForm F T) (p : G) (d : T →ₗ[F] T) (a : ℝ) : Prop :=
  let K := LinearMap.ker d
  let db := pairingSelfDualMeasure ψ (β.comp K.subtype K.subtype)
  ∃ Ω ∈ 𝓝 (0 : K), ∀ S ⊆ Ω, IsOpen S → IsCompact S →
    M.real {u | p⁻¹ * u.val * p ∈ ι '' ((e ∘ K.subtype) '' S)} = a * db.real S

set_option maxHeartbeats 1200000 in
/-- Two fixed exponentials obtained from the same twisted element give the
same centralizer volume coefficient, uniquely determined by either chart. -/
def SignedCentralizerMassStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (e : OpenPartialHomeomorph T H)
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F T) (d : T → T →ₗ[F] T),
    (∀ g, glTwist σ n hσ g = g ↔ ∃ j, ι j = g) → Function.Injective i →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    0 ∈ e.source → (∀ v ∈ e.source, (ι (e v)).val = exp (i v)) →
    β.Nondegenerate → (∀ y z, β y z = signedTraceForm F E n (i y) (i z)) →
    (∀ y w, i (d y w) = i y * i w - i w * i y) →
    let G := GeneralLinear n E
    let θ := glTwist σ n hσ
    ∀ [MeasurableSpace G] (y : G) (M : Measure (twistedCentralizer θ.toMonoidHom y))
      (t : Fˣ) (x x' : T) (p q : G) (a : ℝ),
      t • x ∈ e.source → t • x' ∈ e.source → (i x).charpoly.Separable →
      p⁻¹ * y * θ p = ι (e (t • x)) → q⁻¹ * y * θ q = ι (e (t • x')) →
      SignedCentralizerMass M ι e ψ β p (d x) a →
      (∃ j : H, ι j = q⁻¹ * p ∧ j • x = x') ∧
      ∀ b, SignedCentralizerMass M ι e ψ β q (d x') b ↔ b = a

end Langlands.Endoscopy.Generic
