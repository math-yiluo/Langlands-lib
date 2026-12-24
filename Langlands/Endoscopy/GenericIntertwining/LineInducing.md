# Inducing representations on a transported line

In the nonarchimedean maximal reduction of AGIKMS v3, §§2.1–2.3, an unramified twist of a representation on the source Levi must match the inducing data at each middle Levi. This module derives the required comparison for the parameter transport of `ConeTransport`.

`CompactModel.literalLevi` is conjugation by the chosen lift on the literal Levi groups. `middleRep` pulls the original smooth representation back by its inverse. Admissibility follows by transport of open subgroups under the continuous group equivalence, and finite length follows from preservation under the pullback functor.

`leviIso_point` compares the centralizer scheme isomorphism with `literalLevi`. The commuting square of scheme maps gives the same square on rational points, where the inner automorphism acts by conjugation. Passing to the inverse square and evaluating `TorusLine.transport_apply` proves `atLift_parameter`. Thus on a middle Levi element, the transported character equals the original character at its inverse conjugate.

`lineSource` is the actual source twist at a complex parameter. `atLiftEquiv` applies the pullback and twist comparison `ActualConjugateLeviTwist.pullbackTwistEquiv` to the character identity. It identifies the lift action on `lineSource` with the twist of `middleRep` along `atLift`. The linear map is the identity on the inducing space at every parameter, which gives `atLiftEquiv_constant`. These identities hold on the entire parameter line independently of convergence of standard integrals.
