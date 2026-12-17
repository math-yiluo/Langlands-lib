# Rational normalization along a dominant line

For the GL calculation of AGIKMS, arXiv:2410.13504v3, §1.7, pp. 24–25,
Proposition 2.1.7 on p. 38 and §2.4 on pp. 42–44, one uses the
unnormalized operator $J$ and the normalized operator $R$ on the same
parameter line. `BlockLine.Presentation` records the witnesses in
`IsNormalizedPresentation` for an arbitrary block permutation $w$,
with $R$ regular at zero. The block representations have the same
carrier universe as in `IsInversionPairFactors`. Both rational
families go from the original block induction to the permuted one.
The unnormalized presentation uses the measure self-dual for the
specified additive character. `Presentation.normalized` and
`Presentation.value` recover the Library predicates for $R$ and its
value at zero.

Write $s_i(z)=d_i z$. `Positive w d` asks that the real part of
$d_i-d_j$ be positive on every inversion. Then for any real $c$ the
inequalities $c<\operatorname{Re}(s_i(t)-s_j(t))$ hold simultaneously
for all sufficiently large real $t$. Indeed, each holds beyond
$c/\operatorname{Re}(d_i-d_j)$ and there are finitely many. Applying
this to the convergence condition on $J$ gives a regular point on the
line. The regular point for $R$ is already given. Each denominator
restricts to an entire function nonzero somewhere, so `regular_germ`
gives regularity on a punctured neighborhood of zero.

For irreducible tempered blocks, `denominator_ne_zero` proves that
the denominator of the normalizing scalar $r$ also stays nonzero on a
sufficiently small punctured neighborhood. By `PairTable.shifted` and
uniqueness, the polynomial at each inversion is nonzero. Its spectral
evaluation is nonzero near zero off zero, and the root difference
maps the deleted neighborhood to a deleted neighborhood. Each epsilon
monomial is nonvanishing. Taking all inversions together proves the
claim, including the empty product case.

Finally `Presentation.normalization` divides the cleared identity by
these denominators to give $J(s(z))=r(s(z))R(s(z))$ on that deleted
neighborhood. Neither regularity of $J$ at zero nor a nonzero value of
the unshifted polynomial there is required. The existence of the
normalized presentation remains an input.
