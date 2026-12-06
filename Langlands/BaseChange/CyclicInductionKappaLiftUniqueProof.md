# Uniqueness of κ-lifts

`cyclicInductionKappaLiftUnique` proves `CyclicInductionKappaLiftUniqueStatement` at its universe
parameters `u, v, uV, uV', uW`. This is the Corollary to Proposition 3.11 of Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, Duke Math. J. 78 (1995),
131–192, printed p. 146. If an irreducible admissible representation of `GL_m(E)` has a
κ-lift, the κ-lift is unique up to isomorphism. Here `E/F` is a cyclic extension of
nonarchimedean local fields of characteristic zero, ramified or unramified, and the lift
uses the transfer factor defined by `e₀`. The statement places no condition on the
ramification of `E/F`, and the proof uses none.

## Proof

The Library's `cyclicInductionKappaLiftUniqueFromLocalIntegrability` proves the corollary
under two hypotheses. Both are `KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement`,
taken at the carrier universes `uV` and `uV'` of the two lifts. That proof compares the two lift
identities on the regular transfer of Henniart–Herb 3.8(i). The two κ-twisted distributions
are then proportional on regularly supported tests. Local integrability of the twisted characters
extends the proportionality to all tests. The all-tests independence of twisted characters, as in
Henniart–Herb 3.9, Corollary (ii), then makes the two lifts isomorphic.

The private lemma `positiveRankKappaTwistedLocalIntegrability` proves this hypothesis at every
pair of universes. It composes three Library results:

1. Let `Γ` be an open subgroup of finite index in the units of a finite-dimensional semisimple
   algebra `A` over `F`, and suppose `Γ` contains the commutator subgroup.
   `lieAlgebraSubgroupFourierRegularity` proves `LieAlgebraSubgroupFourierRegularityStatement`.
   This is Harish-Chandra's local summability: the Fourier transform of a `Γ`-invariant
   distribution on `A`, supported in the closure of the conjugates of a compact set, has a
   locally integrable density. `localAlgebraSubgroupCharacteristicConicFiniteness` proves
   `LocalAlgebraSubgroupCharacteristicConicFinitenessStatement`, Howe's finiteness theorem
   for `Γ`-invariant distributions with characteristic conic vanishing.
2. `determinantPreimageCharacterFromLie` turns these two results into
   `DeterminantPreimageCharacterLocalIntegrabilityStatement`. For an open subgroup `N` of finite
   index in `F^×`, the characters of irreducible admissible representations of `det⁻¹(N)` in
   `GL_n(F)` are given by functions that are locally constant on the regular semisimple set.
3. `kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage` applies Clifford theory for
   the open subgroup `det⁻¹(ker κ)`, after Henniart–Lemaire 2010, 2.7. It gives
   `KappaTwistedCharacterLocalIntegrabilityStatement`: for every `n` and every κ, each κ-twisted
   character is given by a function that is locally constant on the regular semisimple set.
   Restricting to `n ≥ 1` gives the positive-rank statement.

Applying the reduction to this lemma at the universes `uV` and `uV'` proves the theorem.
