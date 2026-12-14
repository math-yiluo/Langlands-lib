# Determination by power diagonals on a tame KP cover

For the rank $r+1$ cover with degree $n$ and twist $c$, consider the scalar
of the compact double coset of the section of $\operatorname{diag}(a^n)$,
where $a$ ranges over **all** diagonal tuples. The element of the ordinary
Hecke corner is normalized by the mass of its compact open subgroup.
`kpPowerCosetValue` evaluates a corner character on this element.

Suppose $n$ is prime to $(r+1)(1+2c)-1$, the rank condition on the twist in
Mezo's first assumption. By `cover_mem_center_iff_scalarCenterExponent` the
projection of a central element is then scalar with scalar entry an $n$-th
power. Thus `kpCenter_eq_inl_mul_scalarPower` writes the central element as
a coefficient times a scalar power lift. Two corner characters having the
same values on the coefficients and on the power cosets of constant tuples
consequently have the same central character whenever the latter characters
are supplied. This is `centralCharacter_eq_of_kpPowerCosetValue`.

For a normalized integral splitting at a tame nonarchimedean place,
`equiv_of_kpPowerCosetValue` applies this observation to two irreducible
admissible representations with integral fixed lines and the same genuine
coefficient action. Schur's lemma supplies both central characters. A fixed
vector gives triviality on the intersection of the centre with the lifted
integral subgroup. The power-diagonal spanning assertion of
`kpSphericalPositiveTransfer` and the common central character now allow
`equiv_of_sphericalCorner_eq` to deduce equivalence from equality of all the
power coset values.
