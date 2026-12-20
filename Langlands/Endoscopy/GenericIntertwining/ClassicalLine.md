# The classical product on a positive line

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§2.2–2.3 (pp. 39–42) and §2.5 (pp. 44–47),
write the limiting product as two products over signed inversions.
`ClassicalTable` implements the scalar calculation on a complex line once the
individual spectral factors are supplied.

Use positive indices for the given blocks and negative indices for their
conjugate duals. At $(x,y)$, `pair` is intended for the tensor of the block
at $x$ with the dual of the block at $y$. The reversed pair supplies the
dual factor. At $x$, `tensor` uses the block and the dual standard parameter
of the residual group, and `second` is the second grade of `ClassicalMaximal`.
For both, the negative block supplies the dual factor, using invariance under
simultaneous field conjugation. These conventions specify the inputs. The
module does not construct parameters from representations.

`Direction` requires positive strictly decreasing real parts. On an inverted
pair the argument has slope $d_i-d_j$ or $d_i+d_j$ according to the sign of
$j$. Both have positive real part. A negative image of $i$ contributes the
whole maximal factor at $d_i z$, including its second grade at $2d_i z$.
`inversions` distinguishes the two kinds by a disjoint sum.

`ratio_step` evaluates one factor at the regular point of the continued
product. `prod_weight` computes the product of these ratios over the two
inversion sets. `ratio_product` transports it to any list enumerating them
without repetitions. `Stable` requires that the pair and residual weights
at one are preserved by the signed action and that negating both indices
reverses a pair weight. `product_limit` uses `SignedPermutation.stable` to
cancel both products and `SpectralStep.product_limit` to obtain the limit
one. No regularity of the individual normalizers at zero is required.
