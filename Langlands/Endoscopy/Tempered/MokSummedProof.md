# Proof of the restricted summed comparison of Mok, Proposition 7.4.1

Module: `Langlands.Endoscopy.Tempered.MokSummedProof`. Theorem:
`Langlands.Endoscopy.Tempered.mokSummed : MokSummedStatement`.

## Route

Auxiliary lemmas in `Langlands.Endoscopy.Tempered.MokSummed`:

- `isTorsor_map`: a torsor under a subgroup, transported along a group isomorphism,
  is a torsor under the image subgroup.
- `sum_map_loc`: a sum over a local set `T` of `endo (e x) f - op (e x) f` equals the
  sum over the image `T.map e`.
- the instance `Subsingleton (Case2 1)`: the case (2) group with `r = 1` has no
  orthogonal factor, so its sign vectors are trivial.

`EllipticPair.conclusion`. `SpectralSide.vanishing` applied to the spectral side of
(6.2.2) with the constant `1/2^{q+r-t+1} ≠ 0` gives the vanishing of every piece
`ι̃(N, G^*) tr R^{G^*}_{disc}` and of the elliptic signed sum. `summedOn_of_vanishing`
gives `SummedOn`; dividing by `ι̃(N, G^*) = 1/2` gives `tr R^{G^*}_{disc} = 0`; the
identity (7.4.5) is the generic form of the signed sum (`signedSum_of_generic`)
rewritten over the local set by `ell_eq` and `sum_map_loc`; the torsor statement is
`isTorsor_ell1` transported along `loc`.

`DoubledPair.conclusion`. The same, with the spectral side of (6.2.10) and constant
`1/8`. The companion piece vanishes for every family, so by surjectivity of `memberV`,
`(f^∨)_{M^∨}(φ̇_{1,M^∨}) - f^∨_{G^∨}(φ̇^∨, 1) = 0` for every `f^∨`. The companion
component group is a singleton, so its generic signed sum is
`(f^∨)'_{G^∨}(φ̇^∨, 1) - f^∨_{G^∨}(φ̇^∨, 1)`, which by `descent` is the vanishing
companion difference; this gives `SummedOn Cv univ` and, by reindexing along `locV`,
the companion identity.

`ExceptionalPair.conclusion` (for `odd` true everywhere). Substituting (5.7.22),
`0S = 0` and `i_ψ = -1/4` into (5.7.14) leaves
`|𝒮_ψ|^{-1} (-1/4) ∑ ε(x) (f_G(ψ, x) - f'_G(ψ, s x)) = 0`, hence (5.7.23). By
`sum_op_sub_endo` the signed sum over all of `𝒮_ψ` is its negative, so it vanishes and
`summedOn_of_vanishing` applies; (7.4.6) is its generic form reindexed along `loc`.
Since every factor is odd, `levi odd = ⊤` (`levi_eq_top_of_forall_odd`), its image is
`⊤`, and `isTorsor_univ` gives the range statement.

`mokSummed` combines these, using that `odd2 r` and `odd3 r` mark every factor as odd.
