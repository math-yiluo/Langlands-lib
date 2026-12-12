# Compact intertwiners and the relative cochains

The exterior power of the tangent quotient map intertwines the adjoint
action on the exterior power of the Lie algebra with the action on the
exterior power of the quotient. Surjectivity carries continuity of scalar
coefficients to that quotient. The exterior power vanishes in degrees
above the quotient dimension. In degrees above the Lie algebra dimension,
the whole Lie algebra exterior power vanishes, and hence so do the relative
cochains.

The Harish-Chandra tensor module supplies the weak tangent derivative
required by `tensorCochainsEquivTangentIntertwiners`. On a tangent wedge
and a dual coefficient, this equivalence evaluates the relative cochain
on representatives of the wedge and contracts its coefficient tensor
against the dual coefficient.

The identity `tensorCochainsEquivTangentIntertwiners_conj_apply` uses this evaluation to
transport a twist of the cochains to the compact intertwiners. Acting on
the Lie arguments induces the exterior power of the quotient map. Acting
on the finite-dimensional coefficient induces the transpose on its dual.
Acting on the first coefficient is postcomposition on the intertwiner.
