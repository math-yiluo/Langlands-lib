import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Representation.Exponents.LeviSecondAdjointnessProof
import Langlands.Representation.CuspidalSupport.HarishChandraFiniteness
import Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsProof

/-! # The Harish-Chandra homomorphism (Renard VI.10.5)

The proof applies `harishChandraHomomorphismReductionStatement_holds` to second adjointness
(`leviSecondAdjointness`, Renard VI.9.6), the joint special-compact basis
(`BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`) and the finiteness statement,
which `harishChandraFiniteness_of_centerFunctions` derives from the description of the
Bernstein centre (`Langlands.CuspidalSupport.bernsteinCenterFunctions`, Renard VI.10.4).
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- For every actual rational parabolic `P = MN` of a connected reductive `G` over `k`, there
is a ring homomorphism `z ↦ z_M` from the centre of the smooth representation category of
`G(k)` to that of `M(k)`. It is compatible with normalized induction `i_P^G` and normalized
Jacquet restriction `r_P^G`, and makes the centre for `M(k)` a finitely generated module
over the centre for `G(k)` (Renard VI.10.5, Proposition). -/
theorem harishChandraHomomorphism : HarishChandraHomomorphismStatement.{u, v} :=
  harishChandraHomomorphismReductionStatement_holds.{u, v}
    leviSecondAdjointness.{u, v}
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u}
    (harishChandraFiniteness_of_centerFunctions.{u, v}
      Langlands.CuspidalSupport.bernsteinCenterFunctions.{u, v})

end Langlands.Aubert.General.RepresentedParabolic
