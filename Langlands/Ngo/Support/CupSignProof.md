# Koszul signs in the total cup ring

`Langlands.Ngo.Support.cupSign` proves `CupSignStatement` for the ordinary
cup product. Let $X$ be separated and of finite type over a field of
positive characteristic different from the prime $\ell$. Write $U$ for
the tensor unit in `Db ℓ X.left`. For $x:U\to U[i]$ and $y:U\to U[j]$,
write $a=\iota_i(x)$ and $b=\iota_j(y)$ for the corresponding elements of
`cupRing ℓ X`. With the canonical identifications of iterated shifts,
`ShiftedEnd.incl_mul_comp` and `ShiftedEnd.incl_mul` give

$$
 ab=\iota_{j+i}\bigl(x[j]\circ y\bigr),\qquad
 ba=\iota_{j+i}\bigl(y[i]\circ x\bigr).
$$

The first equality uses $i+j=j+i$ to put both products in the same summand.

## Comparing the composites

In a preadditive monoidal category with signed shift interchange and
unitors compatible with shifts, `shiftProduct_eq` identifies
`shiftProduct y x` with $x[j]\circ y$. The two orders of moving shifts
out of the tensor product differ by $(-1)^{ij}$. Thus `shiftProduct_comm`
equates `shiftProduct y x` with $(-1)^{ij}$ times `shiftProduct x y`
transported from degree $i+j$ to $j+i$. `CupSign.cast_product` absorbs
this transport into the equality of degrees used by `ShiftedHom.comp`.
The resulting identity in `CupSign.comp_comm` is

$$
 x[j]\circ y = (-1)^{ij}\bigl(y[i]\circ x\bigr).
$$

`CupSign.cup_comp` applies this calculation in the ambient derived category
of pro-étale modules with condensed $\overline{\mathbf Q}_\ell$ coefficients.
Here `DerivedCategory.unitorsCommShift` supplies the compatibility of the
unitors. The inclusion $F$ of the bounded constructible category is faithful,
additive and commutes with shifts. For a class $z$ of degree $n$, its
shifted image is $F(z)$ followed by the comparison $F(U[n])\simeq F(U)[n]$.
`CupSign.reflect` uses `ShiftedHom.map_comp` on both composites, moves the
integer sign through the additive map, cancels the common comparison in
degree $j+i$, and uses faithfulness to recover the identity in `Db ℓ X.left`.
Since $\iota_{j+i}$ is additive, `CupSign.cup_comm` now gives
$ab=(-1)^{ij}ba$ in the total ring.

## Odd squares

When $i$ is odd, so is $i^2$. Taking $y=x$ gives $a^2=-a^2$, hence
$\sigma_X(2)a^2=a^2+a^2=0$ where $\sigma_X$ denotes the coefficient
ring homomorphism `cupScalar ℓ X`. The field $\overline{\mathbf Q}_\ell$ has
characteristic zero even when $\ell=2$, so $2$ is a unit there. Its image
is a unit as well, and `CupSign.two_cancel` cancels it to give $a^2=0$.
