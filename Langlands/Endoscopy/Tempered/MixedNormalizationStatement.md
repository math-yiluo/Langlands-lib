# Determinant transport from joint matching on a mixed Levi

`Langlands.Endoscopy.Tempered.MixedNormalizationStatement` is a conditional
criterion for the operator comparison used in [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.2, pp. 181–182. It uses the convention of §1.10, pp. 29–30,
that the pairing is part of the extension, and the product test method of
Lemma 6.3.1, pp. 106–107. It adapts `CoTempered.LeviProductStatement` to a
proper induction with one operator on the entire GL product. The factors may
be permuted and need not be individually self-dual. The group, measure,
extensions and sign are those of [MixedLeviActionStatement](MixedLeviActionStatement.md).

Let $y$ be the tempered residual key with Arthur element zero. Require ECR2
at tempered keys of the same group strictly smaller than the ambient group,
`ResidualComponent` at $(s,\varepsilon)$ and equality of pairings at equal
labels. The action of the lift on the Levi has coordinates
$(\theta,\operatorname{Int}(\varepsilon))$. Write $U$ for the GL extension,
$\Phi$ for its twisted distribution and $T_c$ for the full extension on the
inducing space at the residual class $c$.

The matching relation takes a full Levi test and a function on the GL target
times the two residual targets. Assume the defining weighted trace identity
for every joint match of a product source and a GL target times a finite
sum of residual tensors. The source uses the inverse left translation by
$\varepsilon$ on the residual test. Choose one GL pair $f,g$ for which
$\Phi(f)$ equals the nonzero stable value at $g$. For each supported
residual test require a matching sum giving a joint match with this pair,
and the residual tensor relation when the length differs from one.

In the full even orthogonal residual case require one of two further inputs.

* At this same $f$, source products with residual test on the complementary
  component match the zero function.
* The GL automorphism has a positive period, $U$ fixes a nonzero linear
  functional, and each $T_c$ has some positive power equal to the identity.
  The exponents can depend on the class. This hypothesis concerns the
  operators on inducing spaces. It does not follow in this statement from
  an order assertion for a self-intertwiner on the induced space or for a
  Weyl element.

The conclusion gives `MixedLevi.Compatible`, including commutation with
actual determinant-twist equivalences after incorporation of the residual
shift. It gives the detecting product comparison needed in
[MixedGenericActionStatement](MixedGenericActionStatement.md), the unrestricted
product trace identity and the equality of linear maps

$$ T_{c_j}=\langle s,j\rangle\,(U\otimes\pi_{c_j}(\varepsilon)) $$

for every occurrence $j$. The complementary match allows comparison on all
tests. In the period case Schur's lemma and the fixed functional give a period
for $U$, and [SupportedPowersStatement](SupportedPowersStatement.md) explains
how to recover the individual signs even from supported tests. The criterion
leaves the joint matching, normalization and the alternative inputs explicit.
