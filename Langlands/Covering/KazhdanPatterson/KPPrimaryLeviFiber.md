# Primary power fibres in the Levi

The class grouping in Mezo, *Comparisons of general linear groups and
their metaplectic coverings I*, §9, (29), Lemma 9.1 and Proposition 9.1,
pp. 132–133, motivates the following algebraic reduction. The summation
result takes the support and scalar orbit identities as hypotheses.

For a standard Levi of block shape $B$, `KPLeviClass` is the ordered product
of rational conjugacy class spaces of the blocks. `KPPrimaryLevi B x` means
that every block of $x$ satisfies `KPPrimary`. Write $b$ for the number of
blocks. Over a characteristic-zero field containing a primitive $n$th root,
with $n>0$ and `KPMezoAssumptionOne n r c`, the primary classes mapping to
the class of $x^n$ for such an $x$ are parametrized by $\mu_n^b$. Indeed,
the rank condition restricts to each block because its size is at most $r$.
`KPPrimaryLevi.powerClassEquiv` takes the product of the single-block
equivalences. The cardinality is $n^b$. The natural inclusion of this product
of primary fibres in the full power fibre is injective, and its image contains
the support of any weight supported on blockwise primary classes. This proves
`KPPrimaryLevi.tsum_powerClass`.

For the number field cover in rank $r>1$, `primaryLevi_good_iff` says that
a blockwise primary, good element is exactly an $n$th power of a blockwise
primary element. `goodLevi_iff_pow` supplies a root, then the polynomial
root construction in each block replaces it by a primary root. Conversely
powers preserve primariness in each block, and Levi powers are good.

`hasSum_primaryLevi_of_power` regroups a convergent sum of linear weights
by the power map. In a fibre with primary root $x$, the sum is the sum over
block scalar translates of $x$, assumed equal to the covering weight of
$x^n$. In a fibre without a primary root the preceding criterion and the
covering support hypothesis force that weight to vanish. Any nonzero linear
weight there would give a primary root after conjugating separately in each
block. The regrouping thus proves convergence to the same sum on the covering
side.
