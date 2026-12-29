# Elliptic lifts under a unitary change of character

`ellipticMultiplier` proves `EllipticMultiplierStatement`, the assertion
on lifted parameters associated to the character change in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.1.6. Write $\chi$ for the character of the multiplier $C$
and $\delta$ for the point of a lift $p$.

Two modifications compose by multiplying the characters on the Levi
action and the factors at $\delta$ on the point operator. Comparing
these two fields gives equality of the lifts in `modify_modify_eq`.
Taking reciprocal scalars gives cancellation in both orders, and
commutativity of the scalars gives `twist_modify`.

For a parabolic pair witnessing ellipticity, write $\sigma$ for the
Levi representation and $\tau=\chi\sigma$ for the modified one.
`Multiplier.unitary_char` gives $|\chi|=1$, so $\tau$ is unitary.
The proof of `modified_discrete` checks all the discrete-series conditions.

* Multiplication by $\chi(g)^{-1}$ recovers invariance under $\sigma(g)$
  from invariance under $\tau(g)$ on any closed invariant subspace.
* For a continuous matrix representation $\rho$ of the maximal compact
  subgroup $K$, an intertwiner from $\rho$ to $\tau$ intertwines
  $\chi^{-1}\rho$ with $\sigma$. The latter space is finite-dimensional
  by admissibility of $\sigma$.
* Each $\sigma(k)v$ lies in the span of the $\tau$-orbit under $K$.
  Hence every $K$-finite vector for $\tau$ is $K$-finite for $\sigma$.
  The corresponding continuous matrix coefficients have equal norms
  pointwise, giving square integrability for the same Haar measure on
  the zero group.

`IsElliptic.modify` keeps the parabolic pair and regularity witness.
`modify_essential_iff` transfers essentiality. The theorem
`inductionMultiplier` supplies an imaginary shift $\mu$ of the split
exponent $\nu$, the action formula at $\nu+\mu$ and the equivalence
of the full commutant conditions. Applying the same argument to the
reciprocal multiplier proves the converse. Finally, if $\chi$ is trivial
on `fixedSplit`, the Levi actions there agree, so the extra condition
defining `IsEllipticZero` is unchanged.
