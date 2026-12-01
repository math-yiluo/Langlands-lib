import Langlands.Global.Factors.CuspidalSupportUniquenessReduction
import Langlands.Global.Factors.CuspidalInducingDataRigidityProof

/-!
# Uniqueness of the cuspidal support at the finite places

Getz–Hahn (2024), Corollary 10.7.3, at the finite places: if an irreducible
automorphic operator subquotient of `GL_(r+1)` over a number field is a finite
induced constituent of two families of cuspidal data, the two families agree up to a
permutation and equivalence.

The proof applies the reduction `cuspidalSupportUniqueness_of_rigidity`, which
derives the corollary from rigidity of cuspidal inducing data, to the proved
rigidity `cuspidalInducingDataRigidity` (Jacquet–Shalika 1981 II, Theorem (4.4);
Getz–Hahn 2024, Theorem 10.7.2).
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Uniqueness of the cuspidal support** (Getz–Hahn 2024, Corollary 10.7.3, from
Jacquet–Shalika 1981 II, Theorem (4.4)), at the finite places. The reduction
`cuspidalSupportUniqueness_of_rigidity` applied to the proved rigidity of cuspidal
inducing data `cuspidalInducingDataRigidity`, both at the universes `u` and `uQ`. -/
theorem cuspidalSupportUniqueness : CuspidalSupportUniquenessStatement.{u, uQ} :=
  cuspidalSupportUniqueness_of_rigidity.{u, uQ} cuspidalInducingDataRigidity.{u, uQ}

end Langlands.Global
