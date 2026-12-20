# A discriminant for the CM family

Let $K$ be the base number field and $F$ a family as in `ProductCMRows`.
For a row $i$ of determinant sign $-1$, write $b_i^2=a_i$ for the radical
of the corresponding auxiliary CM field. Take $a_i=1$ on all other rows.
`Family.rowRad` gives these $a_i$ and `Family.discriminant` is
$\delta=\prod_i a_i\in K^\times$. These definitions use the same indexing
as `Family.rowDet`. They give a discriminant with prescribed real sign
and controlled finite square class directly from `ProductCMRamification`
and the disjointness in `ProductCMFamily`.

## Finite square classes

At a finite place $v$ unramified in an auxiliary field, choose a place $q$
above $v$. The identity $b^2=a$ gives $2\operatorname{ord}_q b=
 e(q/v)\operatorname{ord}_v a$ by `order_inclusion`. The ramification index
is one, giving `AuxiliaryField.even_of_unramified`.

For each negative row $i$, the distinguished prime $p_i$ ramifies in its
field and in no other field of the family. `Family.odd_subproduct` takes
the order at $p_i$ of a product over any subset of rows containing $i$.
The order homomorphism turns the product into a sum. The term at $i$ is
odd by the radical hypothesis. The other terms sum to an even integer by
the preceding calculation and the zero order of $1$. In particular the
full product is a nonsquare in the completion and hence in $K$
(`Family.nonsquare_at`, `Family.nonsquare`). If $N_O=2$, the discrete
series sign condition forces the product of the signs to be $-1$, so
some negative row exists and `Family.nonsquare_binary` applies.

## Real sign and charts

Suppose $K$ is totally real. At a real place $v$ extend the embedding
defined by `realChart v` to a complex embedding $\varphi$ of the auxiliary
field. By `Radical.anti`, CM conjugation sends $b$ to $-b$. It acts under
$\varphi$ by complex conjugation, so

$$
  a_v=\varphi(b)^2=-\varphi(b)\overline{\varphi(b)}=-|\varphi(b)|^2<0.
$$

This proves `AuxiliaryField.negative`. Dividing each $a_{i,v}$ by the
corresponding determinant sign now gives a positive real number. Multiplying
and identifying the image of the product of the integral signs with
`Shape.realSign` gives `Family.positive`. The construction
`RealIdentification.ofPositive` in `ProductCharts` supplies `Family.chart`
at every real place.

`Family.single_of_realization` specializes `Family.single` in
`ProductCMAssembly` with this one discriminant and these charts at all
scales. It assumes the sign tests and compatible cuspidal realizations for
all sufficiently large admissible scales. In particular the marked global
and finite image conditions remain hypotheses. The sign and nonsquareness
computations alone do not identify the global class field character of
$\delta$ with the product of the determinant characters.
