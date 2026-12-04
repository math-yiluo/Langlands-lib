# Local holomorphic branches of simple roots

`specializeComplexPolynomial P x` specializes the coefficients of a
polynomial \(P\) in one variable over \(\mathbf C[x_i]_{i \in \iota}\) at a
complex tuple \(x\). For a nonzero complex polynomial \(p\),
`complexRootFinset p` is the finite set of distinct roots of \(p\), as
`mem_complexRootFinset` states. It is defined as the underlying finset of
Mathlib's root multiset `p.roots`, which is empty for \(p = 0\), so
`complexRootFinset 0` is empty even though every complex number is a root
of the zero polynomial.

`exists_hasStrictFDerivAt_mvPolynomial_eval` says that evaluating a
complex multivariate polynomial at strictly differentiable functions
gives a strictly differentiable function. It follows by induction on
the polynomial.

`exists_localComplexRootBranches` concerns a monic \(P\) and a tuple
\(x\) such that the specializations are separable at all tuples near
\(x\). It gives functions \(\psi_t\), one for each root \(t\) of the
specialization at \(x\), with \(\psi_t(x) = t\), each strictly
differentiable at \(x\). Near \(x\) the values \(\psi_t(y)\) are distinct
and are exactly the roots of the specialization at \(y\).

The proof applies the product-domain implicit function theorem to
evaluation of the polynomial. Its derivative in the root variable is
nonzero at \(t\) by separability. The branches through distinct roots
stay distinct near \(x\) by continuity. Over \(\mathbf C\) a separable
polynomial has as many roots as its degree, and the monic
specializations all have the degree of \(P\). So the branches give all
roots near \(x\).
