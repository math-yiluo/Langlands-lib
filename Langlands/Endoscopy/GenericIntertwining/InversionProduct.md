# Inversion products for ordinary and twisted general linear groups

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.4, pp. 42–44, cancel the product of the
maximal ratios by comparing multiplicities. The proof here compares products
over all increasing pairs. It works in a commutative group. For the intended
application the weights are the nonzero values
$$ W(i,j)=L(1,\phi_{\pi_i}\otimes\phi_{\pi_j}^\vee). $$
Then $W(j,i)/W(i,j)$ is the scalar $A(\pi_i,\pi_j)$ in §2.4 by symmetry
of the tensor product. The representation-theoretic identifications of
weights enter as hypotheses.

Write $T(W)=\prod_{i<j}W(i,j)$. A permutation $w$ of the block indices acts
on increasing pairs by sorting $(wi,wj)$. This map has inverse given by
sorting after $w^{-1}$, so `prod_reorder` reindexes an entire product.
For transported weights $V(wi,wj)=W(i,j)$ at distinct indices, a factor of
$T(V)$ after reindexing is $W(i,j)$ unless $(i,j)$ is an inversion, when it
is $W(j,i)$. Thus `ratios_eq` gives
$$ \prod_{(i,j)\in\operatorname{inv}(w)}\frac{W(j,i)}{W(i,j)}
    =\frac{T(V)}{T(W)}. $$
The indexing set is `GeneralLinear.permutationInversions`. Intermediate
totals cancel, giving `ratios_mul` for a composite. This is an identity of
scalars. It imposes no assertion about composition of the operators.

In `stable` take $V=W$. For `twisted`, write $r$ for reversal of the block
indices. The hypothesis is $W(r(wj),r(wi))=W(i,j)$. This corresponds to
$\pi_i\simeq {}^c\pi_{r(wi)}^\vee$ and invariance of the pair factor under
simultaneous conjugation. Take $V(i,j)=W(rj,ri)$. The involution
$(i,j)\mapsto(rj,ri)$ preserves increasing pairs, proving $T(V)=T(W)$ in
`prod_reverse`. Both cases give product one, also for an empty set of pairs.
