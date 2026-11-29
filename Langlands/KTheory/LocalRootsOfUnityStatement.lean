import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The roots of unity of a nonarchimedean local field

The group of roots of unity of a field `F` is the torsion subgroup
`CommGroup.torsion Fˣ` of its multiplicative group. For a nonarchimedean
local field it is finite and cyclic, of some order `n`, and it is then the
group `rootsOfUnity n F` of `n`-th roots of unity. This is the group `E_k`
of C. C. Moore, *Group extensions of p-adic and adelic linear groups* (1968),
§3, printed p. 169 (`moore-1968-group-extensions`), in which the norm residue
symbol takes its values.

This file states the result and does not prove it.
-/

namespace Langlands.KTheory

universe u

/-- For every nonarchimedean local field `F`, of either characteristic, the
torsion subgroup of `Fˣ` has positive cardinality `n`, so it is finite; `F`
contains a primitive `n`-th root of unity, so that subgroup is cyclic; and the
torsion subgroup equals `rootsOfUnity n F`. -/
def LocalRootsOfUnityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let n := Nat.card (CommGroup.torsion Fˣ)
    0 < n ∧ (primitiveRoots n F).Nonempty ∧ rootsOfUnity n F = CommGroup.torsion Fˣ

end Langlands.KTheory
