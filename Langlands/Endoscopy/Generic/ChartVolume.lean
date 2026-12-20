import Langlands.Endoscopy.Generic.RadicalModulus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-! # A local Haar chart from strict differentiability of multiplication -/

noncomputable section
namespace Langlands.Endoscopy.Generic
universe g

/-- A proper ultrametric chart with group law strictly tangent to addition
at the origin identifies Haar volumes on a sufficiently small ball. -/
def ChartVolumeStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F]
    {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V] [ProperSpace V]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]
    (e : OpenPartialHomeomorph V G), 0 ∈ e.source → e 0 = 1 →
    HasStrictFDerivAt (fun p : V × V => e.symm (e p.1 * e p.2) - (p.1 + p.2))
      (0 : V × V →L[F] V) 0 → LocalHaarChart e

end Langlands.Endoscopy.Generic
