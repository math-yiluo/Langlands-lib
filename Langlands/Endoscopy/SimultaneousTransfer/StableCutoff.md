# Cutting stable tests on the auxiliary extension

The auxiliary test space in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, I.2.1, pp. 27–28, has an inverse central character law and
compact support modulo the central torus. This module proves the cutoff
identity needed to patch the stable side of the individual matching equations
on pp. 34–35.

A `StableParameter` is continuous on the base of the auxiliary extension.
It takes the same value on the projection of a regular lift and on any rational
twisted conjugate of the projection of any stably conjugate lift.
`StableParameter.cut` multiplies a test by the indicator of the preimage of
a clopen parameter set. The projection is continuous and kills the auxiliary
central torus, so the product is locally constant and has the original central
character. The same compact set downstairs bounds its support.

`StableParameter.orbital` says that the stable evaluation is unchanged when
the parameter belongs to the clopen and zero otherwise. Each rational class
representative in the stable sum has the same parameter throughout its
orbit by the projection law for the action. The indicated alternative holds
pointwise on the orbit quotient, hence after integration, discriminant
normalization and summation. The proof assumes convergence for the chosen
measures and does not require transport of those measures between classes.
