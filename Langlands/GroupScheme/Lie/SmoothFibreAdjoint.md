# Adjoint operators on fibres of a smooth affine group

Let \(S\) be a commutative \(R\)-algebra, let \(G\) be affine over
\(\operatorname{Spec} R\), and fix an isomorphism \(e:G_S\simeq H\) to an
affine group over \(\operatorname{Spec} S\). Write \(V\) for the Lie module of
\(G\) evaluated on \(R\), with its dual-number kernel description.

`fibreVector e X` changes the coefficients of \(X\in V\) to \(S\), applies
the inverse of the pullback comparison and transports the result by \(e\).
`fibreVector_lie` proves that these operations preserve the bracket. This
follows in order from `lieKernelMapLinear_lie`, `ringBaseChangeLieEquiv` and
`targetMapLinear_lie`. This part works without smoothness.

For smooth \(G\), `smoothFibreEquiv` is the composite of the scalar extension
equivalence `smoothKernelScalarExtension` with the same pullback comparison
and transport by \(e\). Its formula on pure tensors is
\[
  E(a\otimes Y)=a\,\mathrm{fibreVector}(e,Y).
\]
The result `smoothFibreEquiv_conj_ad` identifies the conjugate by \(E\) of
the scalar extension of \(\operatorname{ad}_R(X)\) with
\(\operatorname{ad}_S(\mathrm{fibreVector}(e,X))\).
Indeed, pull a test vector back along \(E\) and use tensor induction.
On \(a\otimes Y\) the equality reduces to bracket preservation multiplied
by \(a\). Additivity handles sums.

This is a consequence of the bracket functoriality and smooth scalar
extension results above. It allows the same integral endomorphism to be
used on the generic and special fibres, even when \(S\) is a residue field.
