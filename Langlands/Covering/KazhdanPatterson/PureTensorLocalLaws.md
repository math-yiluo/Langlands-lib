# Local laws of the factors of a nonzero pure tensor

Let `D : RestrictedProductCocycleData K A` be a family of local central extensions
\(\widetilde G_i\) of groups \(G_i\) by a commutative group \(A\), with lifted levels
\(\widetilde K_i\) (`liftedLevel`), restricted families `D.RestrictedLocalCovers` and the
homomorphism `coverMap` from the restricted families to the global cover (it is surjective when
the index type is nonempty, `coverMap_surjective`; this module does not use surjectivity). Write
\(\iota_i\) for `localEmbedding i`, which sends \(\widetilde G_i\) into the global cover through
the family supported at \(i\) (`RestrictedProduct.mulSingle`).

This module shows that the factors of a nonzero pure tensor on the cover inherit its left and
right transformation laws. In the adelic setting a law of a global function under a local
subgroup at a place \(v\) thereby becomes the same law of its local factor at \(v\).

## Replacing one component

For a restricted family \(x\), an index \(i\) and \(g \in \widetilde G_i\),
`replaceAt x i g` is the restricted family
\[
x \cdot \mathrm{mulSingle}_i\big(x_i^{-1} g\big),
\]
which equals \(g\) at \(i\) (`replaceAt_apply_self`) and \(x_j\) at every \(j \ne i\)
(`replaceAt_apply_of_ne`). Multiplying by a local element at \(i\) only changes the component at
\(i\):

- `mulSingle_mul_replaceAt` and `replaceAt_mul_mulSingle`:
  \(\mathrm{mulSingle}_i(y)\cdot \mathrm{replaceAt}(x,i,g) = \mathrm{replaceAt}(x,i,yg)\) and
  \(\mathrm{replaceAt}(x,i,g)\cdot \mathrm{mulSingle}_i(k) = \mathrm{replaceAt}(x,i,gk)\),
  checked componentwise;
- `localEmbedding_mul_coverMap_replaceAt` and `coverMap_replaceAt_mul_localEmbedding`: the same
  identities after applying `coverMap`, namely
  \(\iota_i(y)\,\mathrm{coverMap}(\mathrm{replaceAt}(x,i,g)) =
  \mathrm{coverMap}(\mathrm{replaceAt}(x,i,yg))\) and its right-hand analogue.

## Products of local values

Let \(M\) be a commutative monoid with zero in which nonzero elements can be cancelled on the
right (`IsRightCancelMulZero`), for example \(\mathbb C\). Let \(F_i : \widetilde G_i \to M\) be
functions and \(S\) a finite set of indices with \(F_i = 1\) on \(\widetilde K_i\) for
\(i \notin S\), so that \(P(x) = \prod_i F_i(x_i)\) is a finite product (`finprod`).

- `finprod_replaceAt`: \(P(\mathrm{replaceAt}(x,i,g)) = F_i(g) \cdot \prod_{j \ne i} F_j(x_j)\).
  The declaration is stated in the setting of this section, a commutative monoid with zero, but
  does not use the cancellation hypothesis. (As mathematics the identity holds in every
  commutative monoid.)
- `eq_mul_of_finprod_replaceAt`: if \(P(x_0) \ne 0\) and
  \(P(\mathrm{replaceAt}(x_0,i,a)) = c \cdot P(\mathrm{replaceAt}(x_0,i,b))\), then
  \(F_i(a) = c\, F_i(b)\). The product \(R = \prod_{j \ne i} F_j(x_{0,j})\) is nonzero because
  \(P(x_0) = F_i(x_{0,i})\, R\). By `finprod_replaceAt` the hypothesis reads
  \(F_i(a) R = c F_i(b) R\), and \(R\) cancels.

## Laws of the factors

Let \(f\) be a function on the global cover with \(f(\mathrm{coverMap}\,x) = P(x)\) for every
restricted family \(x\), and assume \(f(\mathrm{coverMap}\,x_0) \ne 0\) for some \(x_0\).

- `local_left_law`: if \(f(\iota_i(y)\, e) = c\, f(e)\) for every \(e\) in the global cover,
  then \(F_i(yg) = c\, F_i(g)\) for every \(g \in \widetilde G_i\).
- `local_right_law`: if \(f(e\, \iota_i(k)) = c\, f(e)\) for every \(e\), then
  \(F_i(gk) = c\, F_i(g)\).

For the left law, `localEmbedding_mul_coverMap_replaceAt` gives
\(P(\mathrm{replaceAt}(x_0,i,yg)) = f(\iota_i(y)\,\mathrm{coverMap}(\mathrm{replaceAt}(x_0,i,g)))
= c\, P(\mathrm{replaceAt}(x_0,i,g))\), and `eq_mul_of_finprod_replaceAt` concludes. The right
law is the same argument with `coverMap_replaceAt_mul_localEmbedding`.
