# The two forbidden spherical ratios for generic representations

Let $F$ be a $p$-adic field with residue cardinality $q$ and let $A$ be an
irreducible admissible smooth representation of $\mathrm{GL}_2(F)$. Suppose
$A$ has a nonzero Whittaker functional for a nontrivial unitary additive
character and has spherical Hecke spectrum $\{z_0,z_1\}$, in the normalization
of [the standard operators](../../Representation/Unramified/HeckeOperators.md).
`KPRankTwoGenericSpectrumStatement` asserts

$$z_0\ne qz_1,\qquad z_1\ne qz_0.$$

This internal consequence of spherical determination isolates the numerical
obstruction to an exceptional pair in ordinary rank-two induction. The two
ratios correspond to the absolute value and its inverse on a uniformizer.

## Proof

`kpRankTwoGenericSpectrum` compares $A$ with a determinant character. If
$z_0=qz_1$, take $u=\sqrt q\,z_1$ and the character
$g\mapsto u^{\operatorname{ord}(\det g)}$. Its line is smooth by openness
of its kernel, irreducible by dimension and admissible by finite dimensionality.
It is fixed under the integral group. Each labelled representative of the
$i$-th standard double coset acts by $u^i$, as its determinant has order $i$.

For the same representative, let $S\subseteq\{0,1\}$ index the diagonal
positions occupied by uniformizers. The summand in
[`sum_labelledRep_scalar`](../../Representation/Unramified/PrincipalSeriesHecke.md)
contains the square root of the modulus times the product of the selected
parameters. Position zero contributes $q^{-1/2}z_0=u$ when selected,
and position one contributes $q^{1/2}z_1=u$. `exceptional_subset` checks
all four subsets. Thus the sum of translates on the line has exactly the
required Hecke scalar for $\{z_0,z_1\}$, including the two extreme operators.

By `sphericalHeckeSpectrumDetermination` the two representations are equivalent.
The determinant line cannot be generic. Every upper elementary unipotent acts
trivially on it, so applying a nonzero Whittaker functional to a vector with
nonzero value would make the additive character identically one. This rules
out $z_0=qz_1$. Swapping the two entries preserves the Euler polynomial,
hence the spectrum, giving the second inequality.
