# The product of two abelian schemes

For abelian schemes \(A\) and \(B\) over a scheme \(S\), `AbelianScheme.prod A B`
is the abelian scheme whose underlying group scheme is the cartesian monoidal
product of the two group objects of the category of schemes over \(S\). Its
underlying scheme is the fibre product \(A\times_S B\), the chosen pullback of
the two structure morphisms (`prod_X_left`), and its structure morphism is the
first projection followed by the structure morphism of \(A\) (`prod_X_hom`).

The group law is commutative because the product of commutative monoid objects
is commutative (Mathlib's instance for the tensor product of commutative monoid
objects). The structure morphism is smooth and proper as the composite of a base
change of the structure morphism of \(B\) with that of \(A\), and it has
geometrically connected fibres by `GeometricallyConnected.comp`; smooth morphisms
are universally open.

`abelianProductIsPullback` records that the chosen fibre product, with its two
projections, is a pullback square of the two structure morphisms.
