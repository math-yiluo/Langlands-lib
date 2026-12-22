# Multilinear rules on the span of product tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 39–40, gives (3.11), (3.12) and (3.12′) on products of the form
(3.10). The construction here supplies the algebraic justification for
extending such a rule linearly. It is derived from the pointwise product
description of the tests.

For a finite index type \(V\), let \(p\) be a multilinear map from local
complex vector spaces \(H_i\) to \(T\). `ProductEvaluation p X` gives
injective linear realizations \(j_i:H_i\to\mathbb C^{X_i}\) and a linear
evaluation \(e:T\to\mathbb C^{\prod_i X_i}\) satisfying
\[
  e(p(f))(x)=\prod_i j_i(f_i)(x_i).
\]
`functionProduct` and `functionEvaluation` realize this for arbitrary
subspaces of local functions. Independent variation of all the arguments
is important. The proof does not cover evaluation only on a fixed total
height fibre.

Assume every \(X_i\) is nonempty. For arbitrary linear functionals
\(\ell_i\) the proof constructs a linear functional on \(T\) taking
\(p(f)\) to \(\prod_i\ell_i(f_i)\). Replace the point evaluations one
at a time. With the other arguments fixed, the slice in variable \(i\)
on a product is a scalar multiple of \(j_i(f_i)\). Apply a linear left
inverse of \(j_i\), followed by \(\ell_i\), to this slice. After all
replacements, evaluate at any tuple of arguments.

Taking the \(\ell_i\) to be basis coordinates recovers every coordinate
of the tensor product, proving `ProductEvaluation.lift_injective`.
Compose a linear left inverse of the tensor lift of \(p\) with the tensor
lift of a multilinear map \(q\) to obtain `extend`. Its restriction
`descend P q` to the span `products p P` has value \(q(f)\) on every
generator satisfying \(P\). By `ext_products` these values determine
the restriction uniquely, even if the rule was extended arbitrarily
away from the allowed tuples.

This argument concerns algebraic well-definedness. It requires a
multilinear rule on the full family of spaces. The choice of local
extensions in the unstable case and the almost compact support of the
resulting functions are separate issues.
