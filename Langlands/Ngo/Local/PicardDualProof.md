# Dualizing component quotients

`Langlands.Ngo.Local.picardDual` proves [`PicardDualStatement`](PicardDual.md). This is
the passage from the quotient formulas to the dual groups in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.9.2,
pp. 50–53. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

Write \(Y\) for the cocharacter lattice and \(p:Y\to Y_I\) for the
projection to inertia coinvariants. The proof assumes the quotient maps
\(q_0:Y_I\to P_0\) and \(q:Y_I\to P\) with the properties specified below.
The geometric construction of these maps is separate.

## Neutral model

The dual of an additive isomorphism is invertible. Indeed, restriction
along its inverse gives the inverse morphism by `restrictMap_comp`, and
the identity acts trivially on characters. Apply this to the given
bijection \(q_0\).
The isomorphism of dual groups induces an equivalence on the points
of every test scheme. Transporting the unique lifts in `coinvariantDual`
along this equivalence proves the fixed-point characterization.
Surjectivity of \(q_0p\) gives the closed immersion over any base ring.

## Full model

The two surjections from inertia coinvariants to the auxiliary image
and to \(P\) have equal kernels by hypothesis. In `iso_of_same_kernel`,
\(q\) descends along the first surjection. The reverse kernel inclusion
gives injectivity by taking differences, and the two surjectivity
hypotheses give surjectivity and uniqueness. The resulting isomorphism
commutes with the projections from \(Y\). Restriction therefore gives
an isomorphism of the dual groups over the dual torus. As in the neutral
case, the dual of \(qp\) is a closed immersion by surjectivity.

Precomposition with the isomorphism identifies the two spaces of
characters and preserves the equation specifying a lift. This transports
the reflection subgroup test of `auxiliaryImageDual` over any algebraically
closed field. Over \(\mathbb C\), `centreAnnihilator` expresses the test as
unique factorization of \(w\) through `kappaWeyl`. In both cases the subgroup
tested is the inertia image \(w(I)\), as in the proof on p. 53.

## Annihilator of the centre

The equality \(gq_0=q\) gives surjectivity of \(g\) and the commuting
triangle on dual groups. Thus the dual of \(g\) is a closed immersion.
For a test scheme \(U\), `characterPointsEquiv` identifies a point with
a character valued in the units of the global sections of \(U\).
Since \(\operatorname{im}c=\ker g\) by hypothesis, triviality after
restriction along \(c\) says this character kills \(\ker g\). It descends
along \(g\), defining a lift of the given point.
The immersion is a monomorphism, so the lift is unique. Conversely any
lift gives a character trivial on the image of \(c\) since \(gc=0\).
