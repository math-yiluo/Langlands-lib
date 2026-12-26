# Regrouping the splitting at the localizations of the global Levi

`placeRegroup` proves `PlaceRegroupStatement`, the coefficient comparison
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.4.5(i), p. 690, applied to X.4.7 (2), p. 1199.

Write $v(A,B)$ for the Euclidean volume factor into $A+B$. Swapping the
orthonormal bases preserves the Gram volume. The associativity identity
`LeviTriangle.volume_assoc` therefore allows regrouping four subspaces
$A,B,C,D$ by first combining $A$ with $C$ and $B$ with $D$. When $A+C$
and $B+D$ are orthogonal, the three factors combining orthogonal spaces
are one. This proves
$$
 v(A+B,C+D)=v(A,C)v(B,D).
$$
Induct on the finite set of places to identify the product over the
places of the inner coefficients at $p=m\vee l$ with $v(V_m,V_l)$; the
spaces at distinct places are orthogonal by the hypotheses of
`PlaceRefinement`.

Only this join contributes, since a different tuple misses the local join
at some place. Its global lift agrees with that of $l$ because
$V_m\subseteq U$. When the lift is $g$, apply `LeviTriangle.relative_volume`
with $(V_l,V_m,U)$ and interchange the two arguments of the volume factors.
This gives the coefficient identity including the degenerate case, without
dividing by a volume. Summing in $p$ yields the refined coefficient.

The character calculation starts with `placeCharacter`. Expand the
product of local descent sums by the distributive law. When the outer
coefficient is nonzero, every nonzero inner coefficient gives a nonzero
refined coefficient. Thus `placeCharacter` supplies precisely the
integrability needed to move that finite sum outside the integral. The
terms of zero coefficient cause no integrability requirement. Interchange
the two finite sums and apply the coefficient identity.

Finally integrate over the product of local fibres first. For a nonnegative
real function, `lintegral_prod` and almost everywhere integrability of
the inner function give the desired order of integration with only the
inner measure s-finite. Apply this to positive and negative parts, then
to the real and imaginary components. This proves the requisite Fubini
identity for arbitrary outer measure. `integral_fintype_prod_eq_prod`
separates the inner integral into one integral at each place.
