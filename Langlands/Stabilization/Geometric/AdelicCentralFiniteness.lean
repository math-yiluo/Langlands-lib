import Langlands.Global.Adelic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Instances.Matrix

/-! # Central translates meeting a compact adelic set -/

open Langlands.Global

universe u v

namespace Langlands.Stabilization.Geometric

/-- In a commuting semisimple family, only finitely many rational matrices have
a nilpotent perturbation in a given compact adelic set that centralizes the family. -/
def AdelicCentralFinitenessStatement
    (F : Type u) [Field F] [NumberField F] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (Z : Set (Matrix ι ι F))
    (_hcomm : ∀ z ∈ Z, ∀ y ∈ Z, Commute z y)
    (_hss : ∀ z ∈ Z, Module.End.IsSemisimple (Matrix.toLin' z))
    (K : Set (Matrix ι ι (Adeles F))) (_hK : IsCompact K) : Prop :=
  {z ∈ Z | ∃ g ∈ K, (∀ y ∈ Z, Commute g (y.map (diagonal F))) ∧
    IsNilpotent (g - z.map (diagonal F))}.Finite

end Langlands.Stabilization.Geometric
