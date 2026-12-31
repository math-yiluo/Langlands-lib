# The contracting family on rational points

`Langlands.Endoscopy.Tempered.rationalKostantRay` proves
[RationalKostantRayStatement](RationalKostantRayStatement.md) by descending both the base point and the
action in [kostantContraction](KostantContractionProof.md).

Write $e$ for the kernel base change equivalence from the Lie algebra of
$M_K$ to the Lie kernel of $M$ with coefficients in $K$. Galois invariance of
the pinning gives invariance of the principal lowering vector by
`KostantGalois.minus_fixed`. Apply `GeometricLie.fixedEquiv` to its image
under $e$ to obtain $x$. Coefficient extension on Lie kernels is injective,
so $x$ is unique. Write $f$ for coefficient extension. The private
`linearLift` forms $J=e^{-1}\circ f$ and uses $f(cv)=\iota(c)f(v)$ and
$K$-linearity of $e^{-1}$ to show that $J$ is $F$-linear when scalars
act through $\iota:F\to K$.

Evaluate [PinnedRadicalProof.descendedGm](../Weighted/PinnedRadicalProof.md)
at each unit $t$ of $F$ and use the equivalence with rational sections to
define $\alpha(t)\in M(F)$. To compare this family with the action
over $K$, `cocharacter_extend` pulls the unit point back through the base
change isomorphism of the multiplicative group. The character of exponent
one detects its coordinate. Naturality of unit points then identifies
evaluation after base change with extension of the original point.

The descended cocharacter becomes the principal cocharacter over $K$.
Compatibility of the adjoint action with $e$ and `GeometricLie.extend_smul`
give
$$
 J(\alpha(t)\cdot v) = \operatorname{Ad}(\mathrm{principalGm}(p)(\iota(t)))J(v).
$$
Both $x$ and $\alpha$ have been chosen before specifying the topology on
$V$, the contracting unit $s$ or the slice point $y$. For every such choice,
`kostantContraction` now gives convergence to $x$ and, under the coverage
and incidence hypotheses, a rational translate of $X_{i_0}$ equal to $y$.
