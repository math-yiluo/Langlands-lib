# Rigidifying a modification away from the discs

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §4.15, p. 84, uses the homomorphism from local Picard groups
to the global Picard stack obtained by gluing. The construction here
uses the trivialization on the open part of such a gluing to lift the
family to a rigidified Picard functor. The choice of a further marked
point and the comparison of the two descriptions of a test curve are
auxiliary to that construction.

Let $X/k$ be the curve, $t$ a point of $\operatorname{Spec} k$ with
values in a field $\Omega$, $p$ a parameter over $t$, and $J$ a
commutative group scheme on the coefficient scheme. Put
$Y=X_\Omega$ and $J_p=p^*J$. Fix a finite set $s$ of closed points of
$Y$ and a section $x$ over $t$ whose image in $Y$ misses $s$. For an
$\Omega$-algebra $V$, `OpenFrame` consists of a $J_p$-torsor on
$Y_V$ and a section over the inverse image of $Y\setminus s$.
Its arrows preserve the section. The functor `openRestrict` uses
`FamilyDisc.awayMap` to change the algebra.

`OpenFrame.curveComparison` identifies the family defined by
`parameterTests` with the pullback of $Y$, over the coefficient scheme.
The proof checks naturality on both projections. Under this comparison
`Framing.testMark_family` identifies the transported mark with the
pullback of $x$. The disjointness assumption therefore gives a lift
`inclusion` into the open. This lift commutes with a change of test by
monicity of the open immersion.

`evaluate` precomposes the section with this lift. To check restriction,
`along_restrict` projects the two candidate frames to the original
torsor and uses the commutative square of their domains. Compatibility
with contracted product follows by precomposing the pair of sections
before the quotient map. `rigidify` then applies
`MarkedTests.factorComparison` to return to the original parameter
tests. Its restriction comparison and `factor_multiplicative` give
`rigidify_restrict` and `rigidify_product`.

For a commutative group functor $P$ on the test algebras, `OpenFraming`
requires open frames indexed by $P(V)$, with isomorphisms for restriction
and multiplication. `OpenFrame.affineFraming` takes those data to the
input of `AffineFraming.hom`. The construction assumes the open frames
with their comparisons. It does not establish the classification of open
frames by local loop classes or the representability of the rigidified
functor.
