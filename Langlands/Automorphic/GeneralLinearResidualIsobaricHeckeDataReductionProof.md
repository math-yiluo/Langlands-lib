# Proof that the Speh form of the residual Hecke data gives the isobaric form

`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearResidualIsobaricHeckeDataReduction`
proves `GeneralLinearResidualIsobaricHeckeDataReductionStatement.{uV}`: the proposition
`GeneralLinearResidualSpehHeckeDataStatement.{uV}` implies
`GeneralLinearResidualIsobaricHeckeDataStatement.{uV}`.

## Proof

Fix `F`, `r` and a noncuspidal irreducible summand `P`. The Speh hypothesis gives `m > 1`,
`d` with `m (d + 1) = r + 1`, a cuspidal realization `S` of `GL_{d+1}`, a presentation `Q` of
`S` and the Satake data of `P` outside `Q.exceptional`. The triviality of `S` on the split
centre is not used.

For `j : Fin m` let `χ j = HeckeCharacter.normPower F ((m + 1)/2 - (j + 1))`. The isobaric
data are the following.

- The constituent classes `c j` are the classes
  `PositiveRankCuspidalClass.ofFixedRank (S.heckeDeterminantTwist (χ j)).isoClass`. Each has
  rank `d + 1` (`PositiveRankCuspidalClass.rank_ofFixedRank`), so the total rank is
  `m (d + 1) = r + 1`.
- The systems `t j` are the spectral systems of the twisted presentations
  `Q.heckeDeterminantTwist (χ j)`. These are actual presentations of the twisted realizations,
  so each `t j` is attached to `c j` (`PositiveRankCuspidalClass.HasSpectralSystem` holds by
  definition, with both equalities by `rfl`).
- The system `s` of rank `r + 1` has the common exceptional set
  `SpectralSystem.familyExceptional t`. Its eigenvalues are those of `SpectralSystem.finiteSum t`,
  transported along the rank equality by `Sym.cast`.

Since `Sym.cast` does not change the underlying multiset, the Euler polynomials of
`finiteSum t` and `s` agree at every place, by `rfl`.

Let `p` be outside the exceptional set of `s`. It lies outside the exceptional set of `t 0`
(`SpectralSystem.not_mem_exceptional`; `m > 1` gives the index `0`). That set is
`Q.exceptional ∪ (χ 0).finiteHeckeDeterminantTail (d + 1)`, so `p ∉ Q.exceptional`. The
hypothesis at `p` gives the multiset `α` and the spherical character `ψ` of `P`, which is the
character required by the conclusion. It remains to identify `α` with the eigenvalues of `s` at
`p` (`Sym.ext`). By
`CuspidalSpectralPresentation.heckeDeterminantTwist_spectralSystem`, the system of
`Q.heckeDeterminantTwist (χ j)` is the system of `Q` scaled by the uniformizer values of `χ j`
and restricted to a larger exceptional set. Its eigenvalues at `p` are therefore the
eigenvalues of `Q` at `p` scaled by the uniformizer value of `χ j`. The multiset of
`finiteSum t` at `p` is the sum of these multisets, which is the description of `α` in the
hypothesis. The last step closes by `rfl`.

## Source

The constituents follow the isobaric description
`(σ, m) = ⊞_{i=1}^m (σ ⊗ |·|^((m + 1)/2 - i))` in Getz–Hahn, *An Introduction to Automorphic
Representations*, §10.8, pp. 289–290 (PDF pp. 301–302)
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`), with `i = j + 1`.
