import Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonReductionStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityTCProof
import Langlands.Global.Arithmetic.HarrisProposition48IsobaricInvarianceTCProof

/-!
# The unrestricted singleton branch with multiplicity from the totally complex one

Proves `Proposition48MultiplicitySingletonBranchOfTCStatement`: the totally complex
singleton branch of the induction for Harris (1998), Proposition 4.8, with Harris's
Theorem 1.2 with multiplicity, implies the unrestricted singleton branch. The totally
complex premises are supplied by the theorems `cuspidalSpectralRigidityTC` and
`proposition48IsobaricInvarianceTC`, and by the unrestricted cyclic stable descent with
the totally complex instance of the base field forgotten.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- The exact target `Proposition48MultiplicitySingletonBranchOfTCStatement`. The
unrestricted spectral rigidity and isobaric invariance premises are not used: their
totally complex forms are the theorems `cuspidalSpectralRigidityTC` and
`proposition48IsobaricInvarianceTC`. The totally complex cyclic stable descent is the
unrestricted one applied to a totally complex base. -/
theorem proposition48MultiplicitySingletonBranchOfTC :
    Proposition48MultiplicitySingletonBranchOfTCStatement.{uF, uV} := by
  intro hTC hThm12 _ _ hDesc
  exact hTC hThm12 cuspidalSpectralRigidityTC proposition48IsobaricInvarianceTC
    (fun F E _ _ _ _ _ _ _ _ _ => hDesc F E)

end Langlands.Global.Harris
