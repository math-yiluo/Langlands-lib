# Fixed vectors of a representation induced along the outer factor

This module is internal linear algebra used for the invariant normalization defect when the
outer factor of a semidirect product acts freely. It is the standard computation of the
invariants of an induced representation: if a representation of \(G=W\rtimes D\) is induced
from a representation \(V_1\) of the normal subgroup \(W\), then \(V^G\cong V_1^W\) and
\(V^W\cong\bigoplus_{d\in D}V_1^W\). No invertibility of a group order is used.

## Definitions

- `fixedW a` is the submodule of vectors fixed by \(a(w)\) for all \(w\in W\), where
  \(a\) is a family of linear maps indexed by \(W\rtimes D\) (the restriction of `fixed` to
  the image of `SemidirectProduct.inl`).
- `Splitting a`, for a finite group \(D\), is a family of linear maps \(e_d\) (\(d\in D\)),
  with \(\sum_d e_d=1\), \(e_ie_j=0\) for \(i\ne j\), and \(a(g)\,e_i=e_{g_D i}\,a(g)\) for
  all \(g\in W\rtimes D\), where \(g_D\) is the image of \(g\) in \(D\) (the field
  `g.right`). A representation with such a splitting is induced from the image of \(e_1\)
  as a representation of \(W\).
- `Splitting.core` is the submodule of `W`-fixed vectors \(x\) with \(e_1x=x\).

## Results

Assume \(a(gh)=a(g)a(h)\) for all \(g,h\).

- `Splitting.fixedEquiv` is a linear isomorphism from `fixed a` (the vectors fixed by all of
  \(W\rtimes D\)) to `core`. It sends \(x\) to \(e_1x\), with inverse
  \(u\mapsto\sum_d a(d)u\).
- `Splitting.fixedWEquiv` is a linear isomorphism from `fixedW a` to the functions
  \(D\to\) `core`. It sends \(x\) to \(d\mapsto a(d^{-1})e_dx\), with inverse
  \(f\mapsto\sum_d a(d)f(d)\).
- `Splitting.diagonal` takes a splitting of \(a\) to a splitting of `diagonal κ a`, the action
  on \(\operatorname{Hom}_R(R\otimes_{\mathbb Z}L,R)\otimes_R V\) used in the definition of the
  invariant normalization defect. Its pieces are \(1\otimes e_d\).
- `finrank_fixedW_eq`: over a field \(K\) and for \(V\) finite dimensional, a splitting gives
  \[\dim_K V^W=|D|\cdot\dim_K V^{W\rtimes D}.\]
  This follows by comparing dimensions in the two isomorphisms above.

## Proofs

The helper `mul_inr_eq` writes \(g\cdot d\) as \((g_Dd)\cdot w\) with \(w\in W\). With it,
`act_of_mem_fixedW` shows that on `W`-fixed vectors \(a(g\,d)\) equals \(a(g_Dd)\). This
gives `inr_mem_fixedW`: the action of \(D\) preserves the `W`-fixed vectors. It also gives
`sum_mem_fixed`: the sum \(\sum_d a(d)x\) of a `W`-fixed vector is fixed by the whole group.

The commutation rule shows that \(e_d\) preserves `W`-fixed vectors (`piece_mem_fixedW`).
The two orthogonality relations give \(e_de_d=e_d\) (`piece_piece`). In `fixedEquiv` the left
inverse identity is \(\sum_d a(d)e_1x=\sum_de_d\,a(d)x=\sum_de_dx=x\) for a fixed vector
\(x\). For the right inverse identity, let \(u\) be in the core. Then
\(e_1a(d)u=e_1a(d)e_1u=e_1e_da(d)u\), which vanishes for \(d\ne1\). So
\(e_1\sum_da(d)u=e_1u=u\). The proof of `fixedWEquiv` is the same computation
done one coordinate at a time. `Splitting.diagonal` checks the three identities on pure
tensors.
