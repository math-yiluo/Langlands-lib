# Normalization on the two-block line

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.7, pp. 24–25, and §2.2, p. 39, use the
unnormalized intertwiner divided by the normalizing factor. This module proves
the relation on a punctured neighborhood in the rational block models of
`Langlands.NormalizedIntertwining`.

For the swap of the blocks of `twoBlock N k hk hkN`, `Family π` uses the
original parameter for the source, with both blocks and parameters permuted
on the target. Write $A$ and $B$ for the normalizing numerator and denominator.
`Presentation` keeps the inversion factors, the unnormalized presentation $J$
for the self-dual measure, and the normalized presentation $R$ together. Its
cleared identity, with $n$ and $d$ denoting numerators and denominators, is
$$ (A d_J)n_R=(d_R B)n_J. $$
It also requires that $d_R$ be nonzero at the origin. `Presentation.normalized`
packages the first three conditions as `IsNormalizedPresentation`. Applying
`normalized_value` there with the last condition gives `IsNormalizedValue`
for $R$ at the origin. Existence of such a presentation is separate.

`Presentation.normalization` proves $J(z,0)=r(z)R(z,0)$ for all sufficiently
small nonzero $z$ given a nonzero polynomial for the inversion. In fact each
presentation denominator on the line is entire, by analyticity of regular
evaluation. For $R$ one has a nonzero value at zero. For $J$ the unique
inversion has parameter difference $z$, so the real point $c+1$ lies in the
convergence chamber of threshold $c$ and gives a nonzero denominator. Thus
both denominators have isolated zeros. The argument for $B$ uses the same
single inversion, the nonzero epsilon monomial, and isolated zeros of the
polynomial evaluated at $q^{-z}$. Dividing the cleared identity by the three
nonvanishing scalars proves the equality of maps. No value of $J$ at the
origin enters the argument.
