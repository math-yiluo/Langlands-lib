# Two sums on a singleton chamber fibre

`DescentFibreSumsStatement` gives the separate sums needed before the substitution
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.9.7, pp. 931–932. It combines the chamber count of VII.1.1 (4), p. 750,
and VII.5.1 (4)–(6), pp. 812–814, with the local sum of VII.5.9 (2), p. 833,
and its rational evaluation in VII.8, pp. 916–922.

Fix an expansion `E`, its torus data `K` and a normalized pair $p$ with
$W(\mu)=W$. Put $x=[p]$. Assume the Weyl actions are continuous and the
eligible classes over $x$ are finite at every index. The inputs collect the
chamber, refinement and admissible triple statements, the arithmetic and
covering theorems for the rational sum, and the component comparisons.
The normalized fibre over $x$ is $\{p\}$, the chamber stabilizer of $p$ is
$\{1\}$, the central Weyl order is $|W|$, and the admissible lifts at each
torus class are finite.

Fix any comparison `B` at $p$ and quotient test $f$ satisfying `B.Geometry`
and `DescentCorrection.Arithmetic B f`. Require the covering data
`DescentSummand.Cover B z f b` for some scalar $b$ at each triple $z$.
Write $T_z$ for `K.contribution p z`, $m_z$ for its child chamber stabilizer
order and $I_z$ for `DescentSummand.invariant B z`. With
$w(p)=|W(\mu)|\,|\operatorname{fix}(p)|$ the two conclusions are

$$
 \operatorname{expansion}^{-}(x)(f)=w(p)^{-1}\sum_z m_z^{-2}T_z(f),
 \qquad A(x)(f)=w(p)^{-1}\sum_z I_z.
$$

Here $A$ is the parameter invariant distribution. The first expression uses
`DescentReciprocal.expansion`, which replaces the positive fixed component
order in VII.3.2, p. 789, by the reciprocal used in VII.5.8, pp. 828–830.
It keeps the original coefficient, transfer map and principal term. The
identification of that expansion with the endoscopic coefficient and any
comparison of the two sums are separate questions. No substitution of
nonstandard tests or strict rank bound is required here.
