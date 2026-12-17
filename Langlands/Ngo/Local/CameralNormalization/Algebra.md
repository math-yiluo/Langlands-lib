# Detecting étaleness and residue maps by evaluation

These are algebraic lemmas for the local normalization in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.7–3.8, pp. 47–49. They deal
separately with the geometric generic points of the cover and the closed
points of the normalization.

* `etale_of_points` takes a finite-dimensional algebra over $F$ with distinct
  points over an extension $L$, as many as the dimension. After extending
  scalars to $L$ the points are still distinct, by the tensor product
  adjunction. Their linear forms are independent by independence of
  characters. They form a basis of the dual by dimension, so evaluation is
  injective by biduality. Equality of dimensions gives an isomorphism with
  the product of copies of $L$. The product is étale and étaleness descends
  by faithful flatness.
* `unique_residue` uses the integer coordinates of `TameLaurent.Coordinates`.
  Expansion leaves constant terms unchanged, so the constant term in the new
  parameter defines a map $s$ over the disc, surjective on constants. If a
  second map $t$ differed on $b$, then $b-t(b)$, with the second term lifted
  as a constant, would have nonzero constant coefficient. This is a unit
  killed by $t$, a contradiction.
* `residue_of_quotients` considers a finite family of quotient maps $r_w$
  with zero intersection of kernels and a field-valued point $q$. If no
  kernel were contained in $\ker q$, choose an element of each kernel with
  nonzero image under $q$. Their product vanishes but has nonzero image.
  Thus $q$ factors through some $r_w$, and uniqueness of the point on the
  quotient gives the formula for $q$.
