# Whittaker normalization in both orders of a cuspidal word

`cuspidalNormalization` proves `CuspidalNormalizationStatement`. Let
\(V_i\) carry the chosen representative \(\pi_i\) of the class at \(i\),
write \(i^*\) for its reversed index, and let \(\theta_d\) denote the pinned
twist in rank \(d\). The character on each upper unipotent group is the
entrywise character of the same invariant additive character \(\psi\).

## Normalization on one factor

By the supercuspidal Kirillov theorem and equality of the standard and
entrywise characters in positive rank, the Whittaker functionals of each
factor form a line. In `choose_functional` and `factor_functional` choose
\(L_i\) mapping to one under a linear equivalence of that line with
\(\mathbb C\). In particular every such functional is a multiple of \(L_i\).

After identifying the two ranks in a pair, the pairing provides an
equivalence \(e_i^0\) from \(\pi_{i^*}\) to \(\pi_i\circ\theta_d\).
The pinned twist preserves the entrywise character. Hence \(L_i e_i^0\)
is a Whittaker functional on the source, equal to \(c_i L_{i^*}\).
Surjectivity of \(e_i^0\) and nonvanishing of \(L_i\) imply \(c_i\ne 0\).
`normalized_factor` sets \(e_i=c_i^{-1}e_i^0\). Then
\[
  L_i e_i=L_{i^*},\qquad e_i\pi_{i^*}(g)=\pi_i(\theta_d g)e_i.
\]
The use of heterogeneous equality in the second formula keeps track of
the original matrix sizes after undoing the rank identification.

## The tensor action

Let \(R\) be the canonical reindexing of the tensor by reversal. Define
\[
  A=(\bigotimes_i e_i) R,\qquad P(\bigotimes_i x_i)=\prod_i L_i(x_i).
\]
The shape is symmetric by equality of the block sizes. The pinned twist
on an embedded Levi matrix reverses its blocks and applies the respective
pinned twists by `glTwist_leviEmbedding_field`. Injectivity of the Levi
embedding identifies each target block even across the shape equality.
Thus the second factor identity gives the required Levi intertwining
relation for \(A\) on pure tensors. The first and invariance of a finite
product under reversal give \(P A=P\). `build_tensor` extends both
identities by the universal property of the indexed tensor product.

`product_ne` tests \(P\) on a tensor with each factor value nonzero.
`product_mem` multiplies the factor transformation laws to obtain the
Levi Whittaker law. For the analogous product \(P'\) of the same
functionals in reverse order, `product_rev` gives \(P'R=P\) by reindexing.
Consequently \(P'RAR^{-1}=P'\).

## Passing to sections

The Whittaker space on either normalized induction is a line by
`ProductWhittaker.supercuspidal_line`. In the original order the evaluation
hypothesis on \(S\) gives \(P((Sf)(1))=P(f(1))\). In reverse order use
\(P'\) and the evaluation hypothesis on \(T\) to get the same identity.
`fixes_product` applies `ProductWhittaker.fixes` to each, proving the two
claims about all Whittaker functionals. The proof requires no ordering
of the inducing exponents or irreducibility of either induction.
