import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

/-! # The nilpotent cone as a fiber of continuous invariants -/

namespace Langlands.Endoscopy.Generic

/-- Base-field coordinates for a finite family of conjugation invariants. -/
def NilpotentFiberStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
    {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (Matrix ι ι E)ˣ)
    (V : Submodule F (Matrix ι ι E)) [MulAction G V],
    (∀ (g : G) (x : V), (g • x).val = g.val.val * x.val * (g.val⁻¹).val) →
    ∃ (b : ℕ) (χ : V → Fin b → F), Continuous χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧
      χ ⁻¹' {χ 0} = {x : V | IsNilpotent x.val}

end Langlands.Endoscopy.Generic
