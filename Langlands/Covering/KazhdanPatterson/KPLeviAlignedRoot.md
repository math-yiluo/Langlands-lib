# A simultaneous polynomial root in a standard Levi

For a block shape $B$ of $r$ and $x$ in its Levi over a field $F$, put
$g=\operatorname{diag}(x_i)$ in standard coordinates.
`KPLeviClass.IsAligned B n x` means that $g$ belongs to the matrix algebra
$F[g^n]$. The same polynomial must work in every block. This condition implies
that $g$ and $g^n$ have equal centralizers in $\mathrm{GL}_r(R)$ over every
commutative $F$-algebra $R$, by `IsAligned.commute_map_iff`. Indeed, applying
the matrix algebra homomorphism preserves polynomial membership, and a matrix
commuting with the generator commutes with each polynomial in it. The converse
commutation follows by taking powers.

Assume characteristic zero, $n>0$, a primitive $n$-th root in $F$, and
`KPMezoAssumptionOne n r c`. If each $x_i$ is primary, then
`KPPrimaryLevi.exists_aligned` gives $a_i\in\mu_n(F)$ such that the translate
$(a_i x_i)_i$ is aligned. By `KPLeviClass.translate_pow` its power is still
$x^n$. This proves the ambient centralizer assertion in the primary setting
of Mezo, *Comparisons of general linear groups and their metaplectic coverings II*,
§3, Lemma 3.1, pp. 529–530. The statements here concern the matrices themselves.
The further assertions of that lemma about Jordan factors are separate.

The proof uses the polynomial root of $g^n$ from the characteristic polynomial
power criterion. The root commutes with all block scalars, hence lies in the
Levi. `levi_aeval_block` restricts the polynomial identity to each diagonal
block by commuting evaluation with the block diagonal algebra embedding,
reindexing and coordinate projection. Primary scalar uniqueness gives
$x_i=b_i w_i$ for the blocks $w_i$ of the polynomial root and $b_i\in\mu_n(F)$.
Take $a_i=b_i^{-1}$. A common scalar in $\mu_n(F)$ preserves membership in
the power algebra, so `exists_aligned_relative` additionally allows any
specified $a_i$ to be normalized to one.
