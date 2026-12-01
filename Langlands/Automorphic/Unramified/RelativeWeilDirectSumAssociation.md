# Weak association of finite direct sums of relative Weil representations

This module proves that weak association of relative Weil representations with spectral
systems, and with cuspidal classes, is compatible with finite direct sums.

## Representations

- `FiniteRepresentation.eulerPolynomial_directSum_representation`: for a family
  `A : Fin k → FiniteRepresentation ℂ G` over a monoid `G` and `g : G`, the polynomial
  `det(1 − X · g)` on `directSum A` is the product over `i` of the same polynomial on `A i`.
  The proof identifies the direct sum with the product of the carriers
  (`DirectSum.linearEquivFunOnFintype`). Under that identification the action of `g` is the
  componentwise map, and `LocalFactor.eulerPolynomial_conj` and
  `LocalFactor.eulerPolynomial_pi` give the product formula.
- `FiniteRepresentation.isContinuous_directSum`: over a topological group, a finite direct
  sum of continuous representations is continuous. Endomorphism spaces carry their module
  topologies. The map from a family of endomorphisms to the direct-sum endomorphism
  (`DirectSum.lmap`) is `ℂ`-linear between finite-dimensional spaces, hence continuous.
  Composing with the continuous family `g ↦ (A i).representation g` gives the claim.

## Relative Weil groups

Let `E/F` be a Galois extension of number fields and `W_{E/F}` the relative Weil group of the
class family `c`.

- `RelativeWeilGroup.IsWeaklyAssociated.cast` transports a weak association along an
  equality of ranks of the spectral system.
- `RelativeWeilGroup.IsWeaklyAssociated.directSum`: for a nonempty finite family `A i` of
  representations of `W_{E/F}` with `A i` weakly associated with a spectral system `s i` of
  rank `n i`, the direct sum `directSum A` is weakly associated with the numerical direct sum
  `SpectralSystem.finiteSum s`. Continuity is the lemma above, and the rank is the sum of the
  ranks (`rank_directSum`). At almost every finite place `v`, every `s i` is defined at `v`
  and matches `A i`. There inertia acts trivially on each summand, hence on the sum. The
  Euler polynomial of the direct sum at geometric Frobenius is the product of those of the
  summands, which is the Euler polynomial of `finiteSum s` at `v`
  (`SpectralSystem.finiteSum_eulerPolynomial`).
- `RelativeWeilGroup.isWeaklyAssociatedIsobaric_directSum`: if `AdeleQuotient F` is compact
  and each `A i` is weakly associated (`IsWeaklyAssociatedClass`) with a positive-rank
  cuspidal class `π i` over `F`, then `directSum A` is weakly associated
  (`IsWeaklyAssociatedIsobaric`) with the isobaric data `Finset.univ.val.map π`. The proof
  chooses the spectral systems `s i` attached to the `π i`. Their numerical sum, cast to the
  rank of the isobaric data, is a spectral system attached to that data, and the previous
  lemma gives the association.

The nonemptiness hypothesis `[NeZero k]` is used for the existence of a local relative Weil
map at each place `w` above `v`, which the matching condition requires; it is read off from
the summand with index `0`.

## Source

The weak association is that of Henniart 2000, *Une preuve simple des conjectures de
Langlands pour `GL(n)` sur un corps `p`-adique*, §2.2, pp. 443–444: equality of almost all
unramified local factors. The module proves the standard fact that unramified local factors
are multiplicative in direct sums, in the Library's formulation with spectral systems.
