# Schur's lemma for tensor products

Let \(k\) be a field and let \(A, A'\) carry families of operators
\(a_i, a'_i\) and \(B, B'\) families of operators \(b_j, b'_j\) (no finiteness
of dimension is assumed). Suppose every linear map \(A\to A'\) intertwining
the \(a_i\) with the \(a'_i\) is a multiple of one map \(\varphi_0\), and
every linear map \(B\to B'\) intertwining the \(b_j\) with the \(b'_j\) is a
multiple of one map \(\psi_0\). Then every linear map
\(f : A\otimes B\to A'\otimes B'\) with
\(f\circ(a_i\otimes 1) = (a'_i\otimes 1)\circ f\) and
\(f\circ(1\otimes b_j) = (1\otimes b'_j)\circ f\) for all \(i, j\) is a
multiple of \(\varphi_0\otimes\psi_0\).

This is the form of Schur's lemma for an exterior tensor product that is used
to count multiplicities of a product representation
\(\pi_\infty\otimes\pi_f\) of a product group: the intertwiners of each
factor form a line (or are zero), and the statement transfers this to the
tensor product. It is a standard consequence of the separation of points of a
tensor product by slice maps; it is derived here rather than taken from a
source.

## Statements

All in the namespace `Langlands.TensorProductSchur`.

* `exists_eq_smul_map a a' b b' φ₀ ψ₀ hA hB f hfa hfb`: the statement above,
  \(\exists c\in k,\ f = c\cdot(\varphi_0\otimes\psi_0)\), with the
  intertwining hypotheses written as `f ∘ₗ (a i).rTensor B = (a' i).rTensor B' ∘ₗ f`
  and `f ∘ₗ (b j).lTensor A = (b' j).lTensor A' ∘ₗ f`.
* `eq_zero_of_forall_rid_lTensor`: an element \(x\in A'\otimes B'\) with
  \((1\otimes\beta)(x) = 0\in A'\) for every linear form \(\beta\) on \(B'\)
  is zero.
* `rid_lTensor_rTensor`, `lid_rTensor_lTensor`, `dual_rid_lTensor`: the slice
  maps \(1\otimes\beta\) and \(\alpha\otimes 1\) commute with
  \(u\otimes 1\), respectively \(1\otimes v\), and
  \(\alpha((1\otimes\beta)x) = \beta((\alpha\otimes 1)x)\).
* `map_ne_zero_iff`: \(\varphi\otimes\psi\ne 0\) if and only if
  \(\varphi\ne 0\) and \(\psi\ne 0\).

## Proof of `exists_eq_smul_map`

For \(y\in B\) and a linear form \(\beta\) on \(B'\), the slice
\(h_{y,\beta} : x\mapsto(1\otimes\beta)\,f(x\otimes y)\) is a linear map
\(A\to A'\) intertwining the \(a_i\) (by `rid_lTensor_rTensor`), hence equal to
\(c_{y,\beta}\,\varphi_0\).

* If \(\varphi_0 = 0\), all slices vanish, so \(f(x\otimes y) = 0\) by
  `eq_zero_of_forall_rid_lTensor`, and \(f = 0\cdot(\varphi_0\otimes\psi_0)\).
* Otherwise choose \(x_0\) with \(\varphi_0(x_0)\ne 0\) and a linear form
  \(\alpha\) on \(A'\) with \(\alpha(\varphi_0 x_0) = 1\). The slice
  \(g : y\mapsto(\alpha\otimes 1)\,f(x_0\otimes y)\) intertwines the \(b_j\)
  (by `lid_rTensor_lTensor`), so \(g = \mu\,\psi_0\). Evaluating
  \(\alpha(h_{y,\beta}(x_0))\) in two ways (`dual_rid_lTensor`) gives
  \(c_{y,\beta} = \mu\,\beta(\psi_0 y)\). Hence for all \(x, y, \beta\),
  \((1\otimes\beta)\bigl(f(x\otimes y) - \mu\,\varphi_0 x\otimes\psi_0 y\bigr) = 0\),
  and `eq_zero_of_forall_rid_lTensor` gives
  \(f = \mu\cdot(\varphi_0\otimes\psi_0)\) on pure tensors, hence everywhere.

`eq_zero_of_forall_rid_lTensor` uses a basis \(b\) of \(B'\): the coordinate
forms \(\beta = b^*_i\) recover the coefficients of \(x\) in
\(A'\otimes B'\cong\bigoplus_i A'\) (`TensorProduct.equivFinsuppOfBasisRight`).
`map_ne_zero_iff` tests the tensor map on a pure tensor and applies
`Langlands.TensorMultiplicity.tmul_ne_zero` to its image.
