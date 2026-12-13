# Localizing a sum of orbital integrals

The association condition in Clozel, *Représentations galoisiennes associées
aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73
(1991), (4.15) on p. 125 and Lemme 4.10 on p. 128, compares stable sums.
This module derives an integration formula for the case in which the test
sees a single compact open subgroup orbit. It applies to ordinary conjugacy
by taking the identity twist.

Write $T_x(d)=x^{-1}d\theta(x)$. Take finitely many representatives $d_j$
in pairwise distinct twisted classes, let $s=T_g(d_i)$ and let $K$ be a
compact open subgroup of the ambient group $X$. Assume a continuous test
$f$ on $X$ vanishes at all points of these classes outside $T_K(s)$. Let
$H$ be the twisted centralizer of $d_i$ with right invariant measure $\tau$.
For the $i$th quotient use a measure compatible with $\tau$ and the given
Haar measure $\mu$ on $X$. Then `sum_mul_mass` gives

$$
 \tau(\{h\in H:g^{-1}hg\in K\})\sum_j O^\theta_{d_j}(f)
 = \int_K f(T_k(s))\,d\mu(k),
$$

where the factor on the left is converted to a complex scalar via
`ENNReal.toReal`. For Haar measure on $H$, `mass_ne_zero` proves this factor
is nonzero since the measured set is compact, open and contains the identity.

Indeed, every other orbit contributes zero by distinctness. Pull the
$i$th orbit function back from $H\backslash X$ and cut it off on $gK$.
The resulting test is continuous and compactly supported. Its quotient
average is the orbit function times the displayed factor by
`quotientAverage_compactOpen_leftCoset_pullback`. The support assumption
allows dropping the indicator of the image of $gK$ on the quotient.
`IsCompatible.integral_formula` followed by left translation by $g$ gives
the formula. `sum_zero` treats the case of vanishing on all the orbits.

For matrices, `transport_mass` evaluates a conjugate transport of measures
on the inverse image of a conjugate of an open subgroup. If $x^{-1}ax=b$
implements the transport and $g^{-1}ag=w^{-1}bw$, then $x^{-1}gw^{-1}$
centralizes $b$. Assuming this centralizer commutative, the extra conjugation
acts trivially on the transported elements, since the original elements
centralize $a$. Thus the masses computed using $g$ and $w$ agree.
