import Langlands.Stabilization.Ordinary.EllipticFiniteness
import Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroups
import Langlands.Stabilization.StandardModel.MatrixSemisimpleTorus

/-! # Reduction of the finiteness of `E_ell(G,V)` to three standard theorems -/

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary

open Langlands.Stabilization.StandardModel

/-- The finiteness of the ordinary elliptic index set `E_ell(G,V)` follows from the conjugacy of
maximal tori in connected matrix groups, the fact that semisimple elements of such groups lie
in maximal tori, and the Hermite–Minkowski finiteness of open normal subgroups of bounded index
of `Gal(F̄/F)` containing inertia outside a finite set of places. -/
def EllipticFinitenessReductionStatement : Prop :=
  MatrixMaximalTorusConjugacyStatement → MatrixSemisimpleMaximalTorusStatement →
    UnramifiedOpenSubgroupsFiniteStatement → EllipticFinitenessStatement

end Langlands.Stabilization.Ordinary
