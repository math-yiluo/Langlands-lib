import Langlands.Endoscopy.Generic.TwistedSeparation
import Langlands.Endoscopy.Generic.StrictDensity
import Langlands.Endoscopy.Generic.TwistedSubmersion

/-! # Twisted descent from two strict derivatives on a slice -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
open _root_.Polynomial (aeval)

universe g h f k

/-- Parametrize the original points by a transverse slice and the action of
an element of the fixed group. -/
def sliceSource {G H S T : Type*} [Group G] [Group H]
    (ι : H →* G) (c : S → G × H) (b : T → H) (z : S × T) : G × H :=
  ((c z.1).1 * ι (b z.2), (b z.2)⁻¹ * (c z.1).2 * b z.2)

/-- Twisted conjugation on the slice, with the same fiber parameter. -/
def sliceTarget {G H S T : Type*} [Group G] [Group H]
    (θ : MulAut G) (ι : H →* G) (c : S → G × H) (b : T → H) (z : S × T) : G × H :=
  ((c z.1).1 * ι (c z.1).2 * (θ (c z.1).1)⁻¹, b z.2)

/-- Compute the strict derivative in left translated coordinates. -/
def LeftDerivative {F : Type*} [NontriviallyNormedField F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace F E] {L : Type*} [Group L]
    [TopologicalSpace L] (e : OpenPartialHomeomorph E L) (u : E → L) (A : E ≃L[F] E) : Prop :=
  ContinuousAt u 0 ∧ HasStrictFDerivAt (fun z => e.symm ((u 0)⁻¹ * u z)) (A : E →L[F] E) 0

/-- Two strict derivatives with a prescribed ratio of Haar moduli give the
pushforward and fiber identities for an involutive twist. -/
def TwistedSliceStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    {F : Type f} [NontriviallyNormedField F] (K : Type k) [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [Algebra F K] {n : ℕ} (ρ : G →* GeneralLinear n F)
    {S T : Type} [NormedAddCommGroup S] [NormedSpace F S] [IsUltrametricDist S] [ProperSpace S]
    [NormedAddCommGroup T] [NormedSpace F T] [IsUltrametricDist T] [ProperSpace T]
    [MeasurableSpace (S × T)] [BorelSpace (S × T)]
    (ω : Measure (S × T)) [ω.IsAddHaarMeasure] (e : OpenPartialHomeomorph (S × T) (G × H)),
    ChartDensity ω (μ.prod ν) e → e 0 = 1 →
    Continuous θ → Function.Involutive θ → Continuous ι → Function.Injective ι →
    (∀ g, θ g = g ↔ ∃ j, ι j = g) → Function.Injective ρ →
    (∀ m ∈ V, ∀ z : K, aeval z (ρ (ι m)).val.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖) →
    IsClopen V → (∀ j m : H, j⁻¹ * m * j ∈ V ↔ m ∈ V) → 0 < δ →
    (∀ m ∈ V, ∃ (c : S → G × H) (b : T → H) (A B : (S × T) ≃L[F] (S × T)),
      c 0 = (1, m) ∧ b 0 = 1 ∧ LeftDerivative e (sliceSource ι c b) A ∧
      LeftDerivative e (sliceTarget θ ι c b) B ∧
      δ * (addEquivAddHaarChar A.toContinuousAddEquiv : ℝ) =
        (addEquivAddHaarChar B.toContinuousAddEquiv : ℝ)) →
    ∃ P, IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P

end Langlands.Endoscopy.Generic
