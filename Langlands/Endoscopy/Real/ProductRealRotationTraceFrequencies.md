# Local independence and the support of a twisted numerator

Let $k$ be strictly decreasing with positive integral entries. For a signed order $w$, `twistedFrequency` puts $\pm k_i$ at the ordinary circle numbered $w(i)$, with a minus sign when the corresponding flip is set. `twistedWave_eq` rewrites the pullback of the weight character in these coordinates. The distinguished circle drops out because its exponent is zero. The absolute values of the exponents recover the permutation and positivity then recovers the flips. Using `EllipticCohomology.wave_bijective` with trivial sign label, equal characters have equal exponents, so `twistedWave_injective` follows.

## Local independence

`eq_zero_of_eventually_sum_characters` gives a local version of the translation argument for `linearIndependent_monoidHom` in Mathlib. On a connected topological group, a finite linear combination of distinct complex multiplicative characters which vanishes on a neighborhood has all coefficients zero. The characters need no continuity assumption.

Induct on the finite set and choose the newly inserted character $\chi_a$. For $z$ sufficiently close to the identity, subtract $\chi_a(z)$ times the original relation at $y$ from the relation at $zy$. This still holds on a neighborhood of the original point, possibly depending on $z$. The added summand cancels. Induction shows that each old coefficient $c_i$ satisfies $c_i(\chi_i(z)-\chi_a(z))=0$. If $c_i$ were nonzero, the two characters would agree near the identity. Their equalizer subgroup would be open and closed, hence the whole group. This contradicts distinctness. Finally the value at the original point forces the remaining coefficient to vanish.

## Which signs occur

`dense_twistedNumerator_ne_iff` states that the nonzero set of `twistedNumerator t k · y` is dense in the compact torus exactly when $y$ and $t$ agree on the distinguished plane and have the same number of positive planes. By `realEllipticWeylSum` these are exactly the assignments reached by a signed order. Each contributing character has nonzero coefficient by `twistedOrientation_ne`, so local independence rules out vanishing on any nonempty open set. An unreachable assignment gives the zero sum everywhere. This concerns the numerator on the compact torus, before dividing by the common denominator.
