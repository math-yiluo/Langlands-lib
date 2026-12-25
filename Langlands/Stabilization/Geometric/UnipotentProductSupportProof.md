# Restriction and detection of the identity semisimple class

`Langlands.Stabilization.Geometric.unipotentProductSupport` proves
`UnipotentProductSupportStatement`. Its two geometric implications are
also available for `UnramifiedProduct` without the coefficient families.

## Restriction

Choose a point of the orbital class $c$ at $V$ and a point of the bounded
class $k$ at $S\setminus V$. Glue the component tags and points together,
using the disjoint union of local components at each place. The condition
`productClass_mem` puts the resulting point in the product class.

Every point of an orbital class admits a Jordan decomposition. Indeed,
the class has a representative with such a decomposition, and
`JordanPair.translate` transports it by conjugation and central translation.
Take the semisimple part $p$ at the glued point. By
`HasSemisimpleClass.mem_iff`, $p$ belongs to the semisimple class of the
product and its restriction $p_V$ belongs to the semisimple class of $c$.
By `isIdentityClass_iff_mem_range`, a unipotent product gives a torus lift
of $p$. Restricting the lift gives one for $p_V$. This proves
`UnramifiedProduct.unipotent_original`.

## Detection for elliptic products

Suppose $c$ has unipotent index. Then $p_V$ belongs to the image of the
common torus. This property holds for the restriction to $V$ of every point
in the same semisimple class at $S$. To see this, restrict the central
translation and the conjugator to $V$. Conjugation fixes all embedded torus
points by `conj_embedAt`, and one can multiply or divide by the restricted
central translation. The argument works in the whole product group and
requires no assertion about the height of the restricted conjugator.

Ellipticity gives a rational representative $x$ of the product class with
rational semisimple part $s$. At each place of $S$, apply `jordanLocalization`
to this rational decomposition and a local decomposition at the image of
$x$. Thus $s_S$ belongs to the same semisimple class as $p$, so $s_V$ is
in the image of the torus. The archimedean places in the test data give
$V\ne\varnothing$. Applying `rationalAt_mem_range_iff` at $V$ and $S$ in
succession shows that $s$ itself and hence $s_S$ come from the torus.
This proves `UnramifiedProduct.unipotent_of_elliptic`.

## Applications to labels

Apply restriction to the factorization of each split lift. For the final
implication, `EllipticInputs` gives an elliptic original index whenever the
product is elliptic. Write that index as an orbital one. The single nonzero
entry of `pair` identifies the indexed product with the orbital product by
`pair_eq` and `pair_orbital`. Detection for elliptic products then gives
`IdentityProducts`.
