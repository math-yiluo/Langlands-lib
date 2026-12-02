# Fourier injectivity from the smaller ranks and finite projected levels

The theorem `sourceFourierInjectivity_of_finiteProjectedLevels` proves
the zero case of Fourier inversion, `FourierInjectivityStatement`, for one
actual connected reductive group `G` at source normalization. It uses the
following data:

- a maximal split torus `i` and a generic cocharacter `ν`;
- a special vertex compact `K`, with `IsSpecialVertexCompact`, and the
  Iwasawa pair of the minimal standard parabolic with `K`;
- a closed matrix representation `ρ`;
- compact pictures `d r` that all use `K`;
- split-central quotient Haars `μR r` that equal `sourceQuotientHaar` at
  `K`;
- the ambient Haar `RationalDynamicSource.ambientHaar` at `K`, with the
  modular normalization `rationalSemistandardModularNormalization`.

The square-integrable weight and the tempered coefficient inputs are
displayed hypotheses, as in the statement. There are two further
hypotheses:

1. `RationalStrictlyLowerRankSourceFourierInjectivityStatement` at the
   bound `relativeRootRank i`: Fourier injectivity at source
   normalization on every group of strictly smaller relative rank.
2. `RationalCuspidalProjectedLevelsFiniteAt` for `K` and `ρ`: for every
   split component of the centre, every unitary character of its rational
   points and every compact open subgroup, the centrally projected
   cuspidal level span is finite dimensional.

## Proof

Let `f` have zero Fourier family.

1. **Cuspidality.** Every component of the proper Fourier family of `f`
   is a component of the full family, so
   `rationalSemistandardProperFourier_eq_zero_iff` makes the proper
   family zero. The proper Fourier kernel theorem
   `sourceProperFourierKernel` applies with the lower-rank hypothesis. It
   puts `f` in `rationalCuspidalSubmodule`. This is the constant-term
   argument of Waldspurger VIII.2.1.
2. **The split centre.** `exists_isSplitComponent` chooses a split
   component `s` of the centre of `G`. Let `A` be the range of its
   rational points. It is central, and it is closed by
   `isClosed_range_splitComponent`. The proof fixes Haar measures on `A`
   and on `G ⧸ A`. The central weights of the closed matrix height come
   from `rationalSplitCenterHeight`; the ambient L² weights are
   `rationalL2Weights`.
3. **Separation.** `rationalCuspidalDiscreteActionSeparationOfWeights`
   applies to the cuspidal `f`. The finite projected levels are its
   finiteness premise. It remains to show that every discrete series of
   `G` modulo `A` acts by zero on `f`.
4. **The full Levi.** The index `p` of the full set of simple roots has
   parabolic `⊤`, Levi `⊤` and trivial unipotent radical.
   `fullLeviSplitCenter_map` identifies the split centre of the chosen
   Levi model at `p` with `A`. `rationalFullLeviFourierActionVanishing`
   then reduces the vanishing of every discrete-series action to the
   vanishing at `p` of the induced Fourier transform of `f`. It must
   vanish at every representation square integrable modulo the Levi split
   centre.
5. **The zero family.** Let `B` be such a representation and `O` its
   orbit class. `orbitRepresentativeMember` makes `B` a member of the
   representatives of `O`. The component of the Fourier family of `f` at
   the index `⟨p, O⟩`, evaluated at this member, is by definition the
   induced Fourier transform of `f` at `B`. It is zero because the family
   is zero. The same full-Levi argument appears in the rank-zero proof
   `RationalRankZeroFourierInjectivityProof`.

This implements the zero case of Waldspurger VIII.5, with the
smaller-rank reduction of VIII.2.1.

[Waldspurger (2003), VIII.2.1 and VIII.5, printed pp. 321–322 and 331–332](https://doi.org/10.1017/S1474748003000082)
