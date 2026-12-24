# Signed coordinate changes in the type D character formula

For signed permutations $p,v$, `moveSubstitution p v` is the index obtained by substituting `act p t` into the monomial indexed by $v$. The permutation becomes $\sigma_p\sigma_v$. At $i$ the new inversion bit is the exclusive or of the bit of $v$ at $i$ and that of $p$ at $\sigma_v(i)$. Undoing the permutation and toggling the same bits gives an inverse. The composition rule for `act` follows coordinate by coordinate. Reindexing the product of the signs of $p$ by $\sigma_v$ proves `flips_moveSubstitution`.

Write $A_a$ for `Chamber.parityAlternant` from `ProductRealAlternant`. If $\operatorname{flips}(b)=\operatorname{flips}(p)\operatorname{flips}(a)$, the substitution restricts to a bijection of the two parity cosets. Multiplicativity of the permutation signature gives

$$
  A_a(\operatorname{act}(p,t))=\operatorname{sgn}(\sigma_p) A_b(t).
$$

For even degree the denominator transforms by the same signature by `denominator_act`. Cancelling this nonzero scalar proves `Chamber.quotient_act`, including as an equality of totalized quotients at zeros of the denominator.

`Frame.classSum_eq_of_act` applies the result to regular points of a connected compact Cartan under `IsConnectedRealPoints`, with a positive system, independent frame forms and matching discrete orthogonal data. Choose an oriented exponent in the chamber orbit. A substitution with even flip parity preserves the allowed coset. When the orthogonal section satisfies `Stable`, `OrientedSpectrum.iff_parity` also allows odd flip parity. In either case `Frame.classSum_eq_alternant` at both points proves equality of the sums over the oriented classes. The hypothesis on the two points is an equality of their coordinate lists after a signed substitution. The result does not require that substitution to be realized by the real Weyl group, and it does not characterize stable conjugacy.
