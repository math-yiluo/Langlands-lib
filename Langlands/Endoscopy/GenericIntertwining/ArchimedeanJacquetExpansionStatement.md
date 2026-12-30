# Finite expansions by weighted Jacquet integrals

`jacquetExpansions` is a complex submodule of scalar functions of the
exponent $y$ and smooth induced section $F$ at that exponent. Each generator
has, on some translate of the positive cone, the expression

$$
 a(y) \int f(n^{-1}w)\,\eta(F(n^{-1}w))\,\chi(n)^{-1}\,dn.
$$

Here $w$ is the cell representative, $a$ is complex differentiable everywhere,
$f$ belongs to the algebra of adjoint coefficients, and $\eta$ restricts on
smooth vectors to the original form composed with a word of zero Levi Lie
derivatives. The cone may depend on the generator. The definition imposes no
conditions on values outside that cone, and takes the span by finite linear
combinations. Integrals use the total Bochner integral convention in Lean.

`JacquetExpansionStability` asserts closure under precomposition in $F$ by
the infinitesimal action of each real Lie algebra element. It assumes a
generic cell, unitary inducing representation, smooth Whittaker form and
absolute convergence of the original integrals on a translated positive
cone.

The definition comes from the invariant space needed in `JacquetMomentSpaces`.
Moving the differentiation to the identity introduces adjoint coordinates.
The inducing transformation law then gives zero Levi derivatives and affine
functions of the parameter. `JacquetRadicalTransfer` handles the opposite
nilradical, and `JacquetWordBounds` gives the absolute convergence needed to
combine terms on a sufficiently deep cone.
