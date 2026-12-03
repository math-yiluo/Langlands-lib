# Torsion number and Swan exponent from a contained maximal simple type

`supercuspidalClassTypeInvariants` proves
`SupercuspidalClassTypeInvariantsStatement.{uK, uV, uT}` with independent
universes for the field, the supercuspidal representation and the type
carrier. In each case, `SupercuspidalClassContainsType` supplies a
representative `A` of the class and a nonzero intertwiner from the type to
the restriction of `A`.
[Target proposition](SupercuspidalClassTypeInvariantsStatement.md)

## Torsion number

In positive depth the relative chain over `E = K[β]` has period one.
`LatticeChain.subfieldChain_period_mul_ramification` identifies the
ramification index with the period `t` of the original chain.
`LatticeChain.period_dvd_finrank_of_isPrincipalOrder` gives `t ∣ k + 1`.

The class twist by `z : ℂˣ` is induced by the determinant twist with field
character `χ_z(x) = z ^ ord(x)`. Class equality is equivalent to an
isomorphism of the two supercuspidal representatives, which in turn gives
an equivalence of their actions. In positive depth, `simpleTypeSelfTwist`
shows that the twist fixes the class exactly when `χ_z` has finite order
dividing `r = (k + 1) / t`. Since `r` is positive, this is equivalent to
`χ_z ^ r = 1`. At level zero, `levelZeroSimpleTypeSelfTwist` gives the
power criterion directly with `r = k + 1`, using ramification index one
for the trivial parameter extension.

Injectivity of `unramifiedCharacterHom` identifies `χ_z ^ r = 1` with
`z ^ r = 1`. This gives an equivalence between the stabilizer and the
subgroup of `r`-th roots of unity. `Complex.card_rootsOfUnity` gives
torsion number `r` in each case.
[Self-twist criteria](SimpleTypeSelfTwistProof.md)

## Swan exponent

In positive depth, iterate `simpleCharacterRestrictionTheorem` from index
zero to `m - 1`. At that index the restriction group is `U^m(𝔄)` and the
restricted simple character is the trace character attached to `β`.
`heisenbergRepresentation` gives scalar action by the original simple
character on `H¹`. Equivalence on restriction transfers this scalar action
to the beta extension. The other tensor factor is trivial on `J¹`, so the
tensor product, and hence the type, acts on `U^m(𝔄)` by the trace character.

After transport to matrix coordinates, the nonzero image of a suitable
vector under the intertwiner exhibits containment of
`[𝔄, m, m - 1, β]` in the class of `A`. The top nonsplitting result for
pure strata excludes nilpotents in `β + 𝔓^{1-m}`.
`fundamentalStratumLevel` gives normalized level `m / t`.
`supercuspidalSwanLevel` multiplies this rational level by `k + 1`.
Divisibility by `t` then gives the natural Swan exponent
`m * ((k + 1) / t)`.

At level zero the type is trivial on `U¹(𝔄)`. The same intertwiner
provides a nonzero fixed vector, so zero is a normalized level value. All
level values are nonnegative, which makes zero the normalized level.
`supercuspidalSwanLevel` gives Swan exponent zero.

## Sources

- Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups*
  (1993), (6.2.5), printed pp. 204–205, for the self-twist criterion.
  The top stratum and high-level simple character formulas come from (2.3.2),
  printed p. 57, and (3.2.1) ff., printed pp. 98–99, respectively.
  Literature ID `bushnell-kutzko-1993-admissible-dual-gln`,
  SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
- *The numerical local Langlands correspondence for GL_n* (16 November
  2026), `numerical-LLC-route.tex`, Proposition `prop:T2` and §4.4,
  printed pp. 12 and 15–16, for obtaining the Swan formula from the
  normalized level.
  Literature ID `operator-numerical-llc-route-2026-11-16`,
  TeX SHA-256 `b57ba9428a0d664d0c6beed75bbc2a2d0d73638718a8080c2f913b75acbbb3c8`.
