# A geometric special block in the Artin convention

`MixedOperators.ArtinBlock` records a continuous irreducible Weil representation
$B$ over the standalone field of $E$ and a natural number $m$. The uncentered
geometric pair is the special block of $B$ of length $m+1$. Its rank is positive.
This construction relates the two conventions needed to read the GL rows in
AGIKMS, Corollary 4.5.3 and §7.6.

`rep` takes the contragredient of the geometric matrix lift from `MixedBlockLift`
and transports it to the common closure. The change of Weil group cancels on
return to the standalone field. Dual compatibility for the local Weil–Deligne
pair and involutivity of duality then recover the original geometric class in
`parameter`. Thus for any supercuspidal map $c_0$, `label` computes the Artin
label as the singleton segment starting at $c_0([B])$ of length $m+1$. The proof
uses the one-summand decomposition in `BlockLabel.unique`.

At $(w,b)$ the character is the product of the trace of $B$ at the inverse
transport of $w^{-1}$, the $m$-th power of the positive Artin half norm at $w$,
and the trace of the degree $m$ symmetric power at $b^{-1}$. In `trace`, transpose
preserves trace and inversion converts the geometric half norm to the Artin one.
