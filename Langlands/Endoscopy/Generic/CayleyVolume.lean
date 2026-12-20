import Langlands.Endoscopy.Generic.ChartVolume
import Mathlib.Analysis.Normed.Module.Basic

/-! # Local Haar volumes in Cayley coordinates -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Generic
universe g

/-- A Cayley chart in a normed algebra transports a suitable Haar measure
on the additive space to a group Haar measure locally. -/
def CayleyVolumeStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V] [ProperSpace V]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]
    (ρ : G →* A) (i : V →L[F] A) (p : A →L[F] V) (e : OpenPartialHomeomorph V G),
    Function.LeftInverse p i → 0 ∈ e.source → e 0 = 1 →
    (∀ᶠ y in 𝓝 (0 : V), ρ (e y) * (1 - i y) = 1 + i y) → LocalHaarChart e

end Langlands.Endoscopy.Generic
