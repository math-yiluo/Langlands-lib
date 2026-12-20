import Langlands.Endoscopy.Generic.TwistedSlice
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Differentiating the two twisted slice maps -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped _root_.Topology

universe g h f

/-- The product in the chart is strictly tangent to addition. -/
def ChartAddition (F : Type*) [NontriviallyNormedField F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace F E]
    {G : Type*} [Group G] [TopologicalSpace G] (e : OpenPartialHomeomorph E G) : Prop :=
  0 ∈ e.source ∧ e 0 = 1 ∧
  HasStrictFDerivAt (fun p : E × E => e.symm (e p.1 * e p.2) - (p.1 + p.2))
    (0 : E × E →L[F] E) 0

/-- The moving and fixed charts give the two strict derivatives, and the
ratio of their Haar characters is the character of the moving block. -/
def SliceDifferentialStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [ProperSpace M]
    [NormedAddCommGroup T] [NormedSpace F T] [ProperSpace T]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace T] [BorelSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (θ : MulAut G) (ι : H →* G) (m : H) (e : OpenPartialHomeomorph (M × T) G)
    (b : OpenPartialHomeomorph T H) (C : M ≃L[F] M) (L : T →L[F] T),
    ChartAddition F e → ChartAddition F b →
    (∀ᶠ y in 𝓝 (0 : T), ι (b y) = e (0,y)) →
    (∀ᶠ x in 𝓝 (0 : M), (θ (e (x,0)))⁻¹ = e (x,0)) →
    (∀ᶠ x in 𝓝 (0 : M), (ι m)⁻¹ * e (x,0) * ι m = e (C x - x,0)) →
    (∀ᶠ z in 𝓝 (0 : T), m⁻¹ * (b z)⁻¹ * m = b (-L z)) →
    let c := fun p : M × T => (e (p.1,0), m * b p.2)
    ∃ A B : ((M × T) × T) ≃L[F] ((M × T) × T),
      LeftDerivative (e.prod b) (sliceSource ι c b) A ∧
      LeftDerivative (e.prod b) (sliceTarget θ ι c b) B ∧
      (addEquivAddHaarChar C.toContinuousAddEquiv : ℝ) *
        (addEquivAddHaarChar A.toContinuousAddEquiv : ℝ) =
        (addEquivAddHaarChar B.toContinuousAddEquiv : ℝ)

end Langlands.Endoscopy.Generic
