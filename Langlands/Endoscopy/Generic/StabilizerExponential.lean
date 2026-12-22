import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Restriction of exponential coordinates to a nilpotent stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace
universe g u

/-- The original exponential chart, after shrinking, induces a chart on the
stabilizer with source the intersection with the infinitesimal centralizer. -/
def StabilizerExponentialStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [MulAction G Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →ₗ[F] Y),
    Function.Injective i → 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, ρ (e z) = exp (i z)) → IsNilpotent (i x) →
    (∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹) →
    (∀ z, i (d z) = i x * i z - i z * i x) →
    let C := LinearMap.ker d
    let H := stabilizer G x
    ∃ (V : Set Y) (f : OpenPartialHomeomorph C H), IsOpen V ∧ 0 ∈ V ∧ V ⊆ e.source ∧
      (∀ z ∈ V, e z ∈ H ↔ z ∈ C) ∧ f.source = Subtype.val ⁻¹' V ∧
      f 0 = 1 ∧ ∀ z ∈ f.source, (f z).val = e z.val

end Langlands.Endoscopy.Generic
