# The unramified sign in the Henniart–Herb transfer factor

`CyclicInductionSignStatement` evaluates the second transfer factor at
an element regular semisimple after restriction of scalars. The extension
`E/F` is unramified cyclic of degree `d`, the character has kernel the
norm subgroup, and the eigenvector in the definition of the transfer
factor is a unit. The sign is one for odd `d`. For `d = 2k`, it is
`(-1) ^ ord_E(r(γ, σ^k γ))`, where `r` is the characteristic-polynomial
resultant used in the definition of the factor.

The proof uses the expression for the second factor as `ζ ^ n`, with
`ζ = κ(ϖ_F)` of order `d` and `n` the order in `E` of the cyclic resultant
product. The orders of individual cross-resultants are symmetric in
the two indices, since the sign of a swap has order zero. The orders
are invariant under simultaneous cyclic shifts, by norm invariance
under field automorphisms. Summing over ordered pairs of distinct
indices therefore gives `2 n = d S`, with `S` the sum over one row of
cross-resultant orders. If `d` is odd this implies `d ∣ n`. If `d = 2k`,
then `n = k S` and `ζ ^ k` is minus one. The involution `j ↦ -j` pairs
off all row terms other than the index `k`, so only that order enters
the sign.

This identifies the unit normalization of Henniart–Herb, *Automorphic
induction for GL(n)* (1995), §3.3, p. 140, and §7.8, pp. 169–170, with
the sign of Waldspurger, *Sur les intégrales orbitales tordues pour les
groupes linéaires* (1991), II.4, pp. 857–858.
