# Square-zero elements and matrix regularity

`SimilitudeReducedCommutant A` says that every square-zero matrix commuting
with `A` vanishes. This is the linear algebra condition obtained by ruling
out nonconstant polynomial families `1 + t N` in a geometric centralizer.
`similitude_charpoly_separable_of_no_square_zero` deduces separability of
the characteristic polynomial over an algebraically closed field.

The proof is an elementary consequence of Mathlib's
`LinearMap.finrank_maxGenEigenspace_eq`. For an eigenvalue $a$, set
$D=A-aI$ and choose a nonzero linear form $w$ annihilating the proper image
of $D$. If $x$ belongs to both $\ker D$ and $\ker w$, the map
$y\mapsto w(y)x$ has square zero and commutes with $D$ and hence with $A$.
It must vanish, giving $x=0$. By induction on $n$, if $D^n x=0$ and
$w(x)=0$, apply the preceding argument after applying induction to $Dx$.
Thus $w$ embeds the generalized eigenspace in the field. Its dimension,
which equals the root multiplicity, is at most one. Since the polynomial
splits, this proves separability.
