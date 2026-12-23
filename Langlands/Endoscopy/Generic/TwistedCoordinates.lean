import Langlands.Endoscopy.Generic.SliceDifferential

/-! # First-order coordinates for twisted Fourier tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter
open scoped _root_.Topology
universe g h

/-- Halving the moving direction makes the twisted slice tangent to the
ambient chart and permits increments measured in that ambient chart. -/
def TwistedCoordinatesStatement : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [CharZero F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [CompleteSpace M]
    [NormedAddCommGroup T] [NormedSpace F T] [CompleteSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type h} [Group H] [TopologicalSpace H]
    (θ : MulAut G) (ι : H →* G) (e : OpenPartialHomeomorph (M × T) G)
    (f : OpenPartialHomeomorph T H),
    let g := fun x : M => e ((2 : F)⁻¹ • x,0)
    ChartAddition F e → 0 ∈ f.source → f 0 = 1 →
    (∀ᶠ t in 𝓝 (0 : T), ι (f t) = e (0,t)) →
    (∀ᶠ x in 𝓝 (0 : M), (θ (e (x,0)))⁻¹ = e (x,0)) →
    ∃ (r : OpenPartialHomeomorph (M × H) G) (q : OpenPartialHomeomorph (M × T) G),
      (0,1) ∈ r.source ∧ (∀ p ∈ r.source, r p = g p.1 * ι p.2) ∧
      0 ∈ q.source ∧ q 0 = 1 ∧
      (∀ p ∈ q.source, p.2 ∈ f.source ∧ q p = g p.1 * ι (f p.2) * (θ (g p.1))⁻¹) ∧
      (∃ U ∈ 𝓝 (0 : M), Set.InjOn (fun x => g x * (θ (g x))⁻¹) U) ∧
      HasStrictFDerivAt (fun p : (M × T) × (M × T) => q.symm (q p.1 * e p.2) - (p.1 + p.2))
        (0 : ((M × T) × (M × T)) →L[F] (M × T)) 0

end Langlands.Endoscopy.Generic
