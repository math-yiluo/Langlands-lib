# The bottom of the Blattner spectrum

`Langlands.RealReductive.blattnerBottomWeight` proves
`BlattnerBottomWeightStatement`. Wallach, *Real Reductive Groups I* (1988),
§6.7.6(2), printed p. 201, gives the alternating partition formula and the
multiplicity-one consequence for the indicated highest weight. Here the
formula is a hypothesis (`HasBlattnerSpectrum`) on the Lie action. We derive
both multiplicity one and the support bound directly from that hypothesis.

Let $P$ be the positive system of the regular parameter $\lambda$, $C$ its
compact roots and $N=P\setminus C$. Write
$b=\lambda+\rho_P-2\rho_C$. The Harish-Chandra condition gives integrality
of $\lambda-\rho_P$ for this chamber. Regularity gives nondegeneracy and
$\lambda$ is dominant by definition of $P$. The lowest weight calculation
in `CompactCartanWeylTransport` therefore makes $b$ compact dominant integral.

For any compact dominant integral weight $\nu$, take a class $s$ whose
partition count in the formula is nonzero. A positive `Nat.card` gives a
multiset in $N$ with sum
$$s(\nu+\rho_C)-(b+\rho_C).$$
Choose a normalizer representative and use the specified action to apply
`exists_compactWeylDifference`. It supplies a list of roots in $C$ summing
to $\nu+\rho_C-s(\nu+\rho_C)$, empty only if $s=1$. Concatenating the
multiset written as a list and this compact list gives $\nu-b$ as a sum
in $P$.

A list in $P$ summing to zero must be empty, since the imaginary part of
evaluation at the chamber element is positive on every entry. Thus for
$\nu=b$ all nonidentity terms vanish. The identity representative acts
trivially with determinant one. Its argument is zero, with the empty
multiset as the unique partition, so the dimension is one.

For a nonzero highest space the spectrum hypothesis forces dominance and
integrality, and finite dimensionality makes the dimension positive. At
least one partition count must then be nonzero, so the concatenation above
gives the required support bound. No general finiteness theorem for the
partition sets is required.
