# The coefficient involution on restriction of scalars of GL

Let $E/F$ be a finite field extension, $n$ a natural number and $\sigma$ an
$F$-algebra automorphism of $E$. The coefficient part of the unitary GL
twist acts on the $F$-group $\operatorname{Res}_{E/F}\mathrm{GL}_n$.
The construction in `PrincipalCuts.RestrictedGL` derives this action from
the affine Weil restriction of `SplitGL.scheme n E`.

For a commutative $F$-algebra $T$, `coeff` sends $a\otimes t$ to
$\sigma(a)\otimes t$ in $E\otimes_F T$. This is an $F$-algebra
automorphism. To act on the $E$-group's points with these coefficients,
`act` passes to invertible matrices, applies the underlying ring
automorphism to each entry, and passes back. Tensor induction proves that
this commutes with extension along $T\to U$, so `action` is a natural
transformation of group-valued functors. Corepresentability gives the
scheme homomorphism `hom` with the formula `hom_points` on affine tests.

If $\sigma^2=1$, then the coefficient action squares to the identity on
pure tensors and hence on all entries. Affine tests detect equality of
homomorphisms, giving `hom_twice` and the resulting scheme isomorphism
`iso` with inverse equal to its forward map.

At $T=F$, `baseMatrix` uses the canonical comparison of base points with
$\mathrm{GL}_n(E)$. The tensor-unit map $E\otimes_F F\to E$ intertwines
`coeff` with $\sigma$ because $\sigma$ fixes the image of $F$. Naturality
of affine matrix coordinates then gives `baseMatrix_hom`, the entrywise
formula for `hom` in these coordinates. This formula holds for arbitrary
$\sigma$, independently of the order-two hypothesis on `iso`.
