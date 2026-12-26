# Ordinary restriction at strongly regular points

`OrdinaryRestrictionStatement` formulates the change of variables and the
invariant recursion in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.2.7, pp. 338–339. The inputs express the
geometric identifications needed in this argument. In the application
$X$ is the inner twisted space and $H$ its untwisted model.

## Raw weighted integral

For a regular ambient point $p$, use the left quotient by the rational
points of the neutral centralizer in the chosen model. In the notation of
II.1.2, pp. 185–186, `regularJ` is

$$
 D^X(p)^{1/2}\int_{X_p(F)\backslash X(F)}
 \omega(x) f(x^{-1}p x) w(x)\,d\dot x,
$$

where the quotient uses the acting group of $X$, and conjugation uses
its twisted action. `weightedOrbit` gives zero when the character is
nontrivial on the neutral centralizer. The source orbital measures supply
the quotient measure. The real weight $w$ is an input, with the choice
of measure on the relative real space incorporated in it. In III.2.7 the
characters are trivial.

`TestRestriction` includes the two inclusions on space and group points,
the pullback on compact tests, and its descent to invariant quotients.
`RegularOrbitMap` requires a measure-preserving measurable equivalence as
in III.2.3(3), compatibility with representatives, conjugation and the
characters, the same character-kernel test, and matching discriminants
and weights. The first conclusion transfers integrability in both
directions and identifies the two raw weighted integrals. Convergence
on either side is a separate analytic question.

## Invariant recursion

`OrdinaryRestriction` applies this comparison at every Levi point
strongly regular in the ambient group. The transpose of Levi restriction
must identify its orbital evaluation with the corresponding evaluation
in the model. The hypotheses identify both compact $J$ rows with the
integrals above on these evaluations and assume generation of the
regular geometric subspace by them.

The proper Levi indices are in bijection. For each matched pair the
restriction of almost compact classes commutes with the two $\phi$ maps
as in III.2.6, and the lower invariant integrals compare on these classes
by the induction input. The conclusion states preservation of regular
support by the Levi transpose and equality of the invariant integrals on
restricted tests. It uses the measure coordinates of the rows and the
compatible quotient measures of III.2.7. The geometric construction of
the restriction maps, the identity of Arthur weights, the generation
hypothesis and the lower comparisons are outside this implication.
