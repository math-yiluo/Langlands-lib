# Nondegeneracy of the traces in similitude covolumes

`lieAlgebraTraceForm` and `realSkewTraceForm` restrict the regular trace pairing \((x,y)\mapsto \operatorname{Tr}(L_{xy})\) to the rational similitude Lie algebra and the tangent space of the real slice.

The regular trace of a finite-dimensional simple rational algebra is nondegenerate and invariant under its involution. If a skew vector pairs trivially with all skew vectors, pair it with \(y-\sigma(y)\) for any ambient vector \(y\). Involution invariance and cyclicity identify this pairing with twice the pairing with \(y\). Ambient nondegeneracy then forces the skew vector to vanish.

An element of the rational similitude Lie algebra orthogonal to the entire Lie algebra pairs trivially with \(1\), so its regular trace vanishes. The sum of that element and its involution is a scalar. Its trace is zero, and the trace of \(1\) is the positive rational dimension of the algebra. The scalar is therefore zero, and the preceding skew argument applies. For a full order and positive level, the basis of the congruence Lie lattice extends to a rational basis of this Lie algebra, so its trace Gram determinant is nonzero.

At the real place, the regular trace form is the scalar extension of the rational form, as seen by writing both matrices in the basis extended from the rational algebra. The trace is still invariant under the involution, by checking on pure tensors and using linearity. The skew argument gives nondegeneracy on `realSkew`, the tangent space used in the real density condition.
