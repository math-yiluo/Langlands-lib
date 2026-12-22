# Powers of adjoint maps under extension of the base field

Let \(K/k\) be a field extension.

## Linear algebra

- `mem_of_one_tmul_mem_baseChange`: for a \(k\)-subspace \(W\subseteq V\) and \(v\in V\), if
  \(1\otimes v\in K\otimes_k W\) (`W.baseChange K`) then \(v\in W\). The extension of scalars of
  the quotient map \(V\to V/W\) kills \(K\otimes_k W\), so \(1\otimes\bar v=0\) in
  \(K\otimes_k V/W\); since \(K\) is faithfully flat over \(k\)
  (`Module.FaithfullyFlat.one_tmul_eq_zero_iff`), \(\bar v=0\).
- `mem_range_of_one_tmul_mem_range_baseChange`: for a \(k\)-linear map \(f\), if
  \(1\otimes v\) lies in the range of \(f_K\) then \(v\) lies in the range of \(f\). The range of
  \(f_K\) is the extension of scalars of the range of \(f\)
  (`Langlands.Algebra.range_baseChange_eq`).

## Adjoint maps

For a Lie algebra \(L\) over \(k\), with the Lie algebra \(K\otimes_k L\) over \(K\):

- `ad_one_tmul`: \(\operatorname{ad}(1\otimes x)=(\operatorname{ad}x)_K\), checked on pure
  tensors by \([1\otimes x,a\otimes y]=a\otimes[x,y]\); `ad_one_tmul_pow` is the same for powers.
- `ad_pow_lieEquiv_apply`: a Lie algebra equivalence \(e\) satisfies
  \((\operatorname{ad}e(x))^n(e(y))=e((\operatorname{ad}x)^n y)\), by induction on \(n\).

## Group schemes

Let \(G\) be an affine group scheme of finite type over \(k\), with Lie algebra
\(\mathfrak g\) (`lieKernel G k`), and \(G_K\) its base change along \(\operatorname{Spec}K\to
\operatorname{Spec}k\).

- `baseChangeLieEquiv K`: the equivalence of Lie algebras over \(K\)
  \(K\otimes_k\mathfrak g\cong\operatorname{Lie}(G_K)\), the composite of
  `kernelScalarExtensionLieEquiv` (\(K\otimes_k\mathfrak g\) with the tangent kernel of \(G\) on
  \(K\)-dual numbers) and the inverse of `kernelBaseChangeLieEquiv` (that kernel with the Lie
  algebra of \(G_K\)).
- `baseChangeVector K X`: the image of \(1\otimes X\) under this equivalence. By
  `baseChangeVector_eq_kernelFieldExtension` it is the image of \(X\) under the field extension
  map `kernelFieldExtension` of tangent kernels: both send \(X\) to the point of the tangent kernel
  of \(G\) on \(K\)-dual numbers induced by \(k\to K\), read in the Lie algebra of \(G_K\).
- `ad_baseChangeVector_pow_apply`: under the equivalence, the powers of
  \(\operatorname{ad}X_K\) are the extensions of scalars of the powers of
  \(\operatorname{ad}X\).
- `ad_baseChangeVector_pow_eq_zero`: if \((\operatorname{ad}X)^n=0\) then
  \((\operatorname{ad}X_K)^n=0\).
- `mem_range_ad_pow_of_baseChangeVector`: if \(X_K\) lies in the range of
  \((\operatorname{ad}X_K)^n\) then \(X\) lies in the range of \((\operatorname{ad}X)^n\). Pulling a
  preimage back along the equivalence shows that \(1\otimes X\) lies in the range of
  \(((\operatorname{ad}X)^n)_K\), and the linear algebra above applies.
