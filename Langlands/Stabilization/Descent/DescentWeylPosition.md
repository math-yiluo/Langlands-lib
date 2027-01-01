# Weyl transport of a matrix representative

`DescentWeylPositionStatement` is an internal comparison for changing the
representative in a Weyl orbit of torus indices. It keeps the same global
triplet `X`, geometric torus `T`, dual embedding `N.j` and matrix lift
`N.lift`. It assumes `T.Geometric`, a dual model of the quasi-split group
whose torus embedding is `N.j`, and equality of the lift with `X.dualTwist`.

For each `w : T.weyl` it asks for a representative in the geometric group
and a dual normalizer `y`. The geometric conjugation `e` must commute with
the twist and induce `w` on the conorm quotient. The dual action on the
torus is pullback along `e.inv`. Conjugation of the lift contributes an
additional torus factor `correction`. Thus `move z` multiplies the pullback
of `z` by this factor. Over the identity one may take `y = 1` and `move`
equal to the identity. These choices need not be multiplicative in `w`.

The second assertion transports an existing position of a datum `D`.
If conjugation by `x` in the dual group puts its element at `N.j z * N.lift`,
then conjugation by `y * x` puts the same element at `N.j (move z) * N.lift`.
Existence of the initial position is a separate input.

The comparison comes from the normalizer description of `T.Carries` and
`DualModel.compare` applied to the inverse torus conjugation. Commutation
of the two torus actions makes the commutator of `y` and `N.lift`
centralize `N.j.range`. Since the lift normalizes the dual group, the
commutator belongs to the dual group. The centralizer equality in
`DualModel.isDual` then accounts for the torus correction.
