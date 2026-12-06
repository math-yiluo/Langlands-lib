# Block induction of real discrete series as a standard module

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard`.
Auxiliary lemmas are in the namespace
`Langlands.NormalizedIntertwining.Archimedean.LeviTensor`. The main theorem
`realReverseInducedKernel` is in `Langlands.NormalizedIntertwining.Archimedean`.

Let `G = GL_N(ℝ)` and `K = O(N)` (`unitaryCompact ℝ N`). Let `B` be a block shape of `N`,
`δ_i` irreducible admissible blocks of `GL_{n_i}(ℝ)` and `s_i` complex parameters. Suppose
each `δ_i` has a Langlands parameter consisting of a single real block `x_i`
(`IsRealLanglandsParameter (δ i) [x i]`). Then this module shows that the block induction
`I(δ, s)_K` (module `Archimedean/Basic`) is `(𝔤, K)`-isomorphic to the `K`-finite functions of
the real standard module `realStandardModule N ds`. Here `ds` is the list of the blocks
`x_i ⊗ |det|^{s_i}`, in the order of the blocks of `B`.

Moeglin–Waldspurger (1989, Chapter I) use this identification implicitly. It is "inducing in
stages": each discrete-series block is the standard module of its own parameter, and inducing
these blocks from the standard parabolic subgroup of shape `B` gives the standard module of
the concatenated list. Combined with the Library's kernel property of intertwiners between a
Langlands-ordered real standard module and the standard module of the reversed list
(`RealReverseIntertwinerKernel`), it proves `ReverseInducedKernelFor ℝ realParameterSystem`
(module `ReverseInducedKernel`). This is the real half of `ReverseInducedKernelStatement`.

Here a `(𝔤, K)`-map is a member of `HarishChandraPair.coefficientIntertwiners`.

## Statements

Lists of twisted blocks (for `x : Fin c → RealBlock`, `s : Fin c → ℂ`):

- `realTwistedList x s`: the list `[x_0 ⊗ |det|^{s_0}, …, x_{c-1} ⊗ |det|^{s_{c-1}}]`, built
  with `RealComplexTwist.realBlockComplexTwist`.
- `flat_singleton`: flattening the one-element lists `[y i]` gives `List.ofFn y`.
- `RealCartanBlockLayout.realRank_singleton`: `realRank [x] = x.rank`.
- `realBlockExponent_complexTwist`: twisting by `|det|^c` adds `Re c` to the real exponent.
- `realInducedBlockAt_singleton`: if the one-block list `[x]` has an induced block at position
  `p`, then `p = 0` and `x` is that induced block.
- `sz_twisted`, `realRank_twistedList`: if `x_i` has rank `B.size i` for every `i`, then the
  twisted one-block lists have sizes `B.size` and `realTwistedList x s` has rank `N`.
- `realPositionCharacter_twistedList`: at the position `B.indexEquiv ⟨i, a⟩` (entry `a` of
  block `i`), the inducing character of `realTwistedList x s` is the character of `[x i]` at
  `a` times `|t|^{s_i}`. This is the hypothesis `hχ` of the block-transfer lemmas.
- `realInducedBlockAt_twistedList`: the induced blocks of `realTwistedList x s` sit at the
  positions `start B.size i + a`. They are the induced blocks of `[x i]` at `a`, with
  exponent shifted by `s_i`.

Block restrictions and transfers (with `hx : ∀ i, (x i).rank = B.size i`):

- `blockRestriction_mem_realStandardModule`: the restriction `blockRestriction s i h` of a
  function `h` in `realStandardModule N (realTwistedList x s)` to block `i` (module
  `LeviRestriction`) lies in `realStandardModule (B.size i) [x i]`.
- `blockRestriction_mem_kFiniteFunctions`: the same for `K`-finite functions.
- `transfer_mem_realStandardModule`: for transfer data `D` whose block spaces are the
  `K_i`-finite functions of `realStandardModule (B.size i) [x i]`, the transfer
  `D.transfer κ h` of every `h ∈ D.S` lies in `realStandardModule N (realTwistedList x s)`.

Block isomorphisms:

- `coe_rightTranslation_of_isRealStandardIntertwiner`,
  `coe_rightDerivative_of_isRealStandardIntertwiner`: the two clauses of
  `IsRealStandardIntertwiner` for a map into a block, written as identities of functions on
  `GL_n(ℝ)`.
- `exists_blockEquiv b x hb hx`: an irreducible admissible block `b` of `GL_n(ℝ)` with
  Langlands parameter `[x]` is isomorphic to the `K`-finite functions of
  `realStandardModule n [x]`. The isomorphism is a linear isomorphism `E` that satisfies
  `IsRealStandardIntertwiner`.

Block induction as a standard module:

- `exists_realInducedEquiv δ s x hδ hx ds hds`: for irreducible admissible blocks `δ_i` with
  Langlands parameters `[x_i]` and `ds = realTwistedList x s`, there is a linear isomorphism
  `e` from the `K`-finite functions of `realStandardModule N ds` onto `I(δ, s)_K`, and `e` is
  a `(𝔤, K)`-map from `(realStandardRep N ds, realStandardLie N ds)` to
  `(inducedRep δ s, inducedLie δ s)`.

Intertwiners to the reversed block induction:

- `isRealStandardIntertwiner_of_mem`: a `(𝔤, K)`-map between the `K`-finite functions of two
  real standard modules satisfies `IsRealStandardIntertwiner`.
- `ofFn_revPerm`: `List.ofFn (f ∘ Fin.revPerm⁻¹) = (List.ofFn f).reverse`.
- `realTwistedList_revPerm`: reversing the blocks and parameters reverses the twisted list.
- `isRealLanglandsOrdered_twistedList`: if every `x_i` has real exponent `0` and `Re s_i` is
  antitone, then `realTwistedList x s` is Langlands-ordered.
- `realReverseInducedKernel : ReverseInducedKernelFor ℝ realParameterSystem`. Let `δ_i` be
  irreducible admissible discrete-series blocks of `GL_{n_i}(ℝ)` and let
  `Re s_1 ≥ ⋯ ≥ Re s_r`. Then every `(𝔤, K)`-map `T` from `I(δ, s)_K` to the induction of the
  reversed blocks with reversed parameters vanishes on every proper `(𝔤, K)`-submodule of
  `I(δ, s)_K`.

## Proof notes

- `realPositionCharacter_twistedList` and `realInducedBlockAt_twistedList` combine the
  Library's description of the characters and induced blocks of a flattened list
  (`RealLeviSlices.realPositionCharacter_flat`, `RealLeviSlices.realInducedBlockAt_flat`) with
  the effect of a twist (`RealComplexTwist.realPositionCharacter_map_complexTwist`,
  `RealComplexTwist.realInducedBlockAt_map_complexTwist`).
- `blockRestriction_mem_realStandardModule`: membership in the principal series is
  `blockRestriction_mem_principalSeries`. For the Fourier conditions, an induced block of
  `[x i]` forces `B.size i = 2`. The vanishing of the block coefficient then follows from the
  vanishing of the corresponding coefficient of `h` at position `start B.size i`
  (`blockFourierCoefficient_blockRestriction_eq_zero`, module `LeviRealFourier`).
- `transfer_mem_realStandardModule`: membership in the principal series is
  `TransferData.transfer_mem_principalSeries`. An induced block of the twisted list at
  position `p` lies inside a block `i` of size `2` with `p = start B.size i`. Its Fourier
  condition is `TransferData.blockFourierCoefficient_transfer_eq_zero`, whose hypothesis is
  the Fourier condition of `realStandardModule 2 [x i]` evaluated at the identity.
- `exists_blockEquiv`: the parameter map `T` of `IsRealLanglandsParameter` is nonzero and
  satisfies `IsRealStandardIntertwiner`. Its kernel is a `(𝔤, K)`-submodule of the standard
  module of `[x]`, which is irreducible by `realTemperedStandardIrreducible` (a one-block
  list has constant exponent). So the kernel is `0`. `T` is surjective by
  `IsRealStandardIntertwiner.surjective`, since `b` is irreducible.
- `exists_realInducedEquiv` applies `exists_inducedEquiv` (module `LeviGKEquiv`) with
  `κ = realCompactFactor N`, `V = realStandardModule N ds`, block spaces the `K_i`-finite
  functions of `realStandardModule (B.size i) [x i]`, and `E_i` from `exists_blockEquiv`. The
  hypotheses are the Library's smoothness and stability of real standard modules under right
  translation and right derivatives (`contMDiff_of_mem_realStandardModule`,
  `rightTranslation_mem_realStandardModule_of_mem`,
  `rightDerivative_mem_realStandardModule_of_mem`, and their `K`-finite versions from
  `RealStandardModuleGKModule`), together with the two block lemmas above.
- `realReverseInducedKernel`: each `δ_i` has a parameter `[x_i]` with `realBlockExponent x_i
  = 0`, from `IsDiscreteSeriesBlock`. `exists_realInducedEquiv` gives `e₁` for `(δ, s)` and
  `e₂` for the reversed data, whose twisted list is the reverse of `ds`
  (`realTwistedList_revPerm`). The list `ds` has rank `N` and is Langlands-ordered. So the
  Library's `realReverseIntertwinerKernelReduction`, applied to the proved inputs
  `realLeviChartIntegrable`, `realLeviParabolicIntegration` and
  `realTemperedStandardIrreducible`, says that every `(𝔤, K)`-map from the standard module of
  `ds` to that of its reverse vanishes on every proper `(𝔤, K)`-submodule.
  `le_ker_of_linearEquiv` (module `LeviGKEquiv`) carries this along `e₁` and `e₂` to `T` and
  `W`.

## Reference

C. Moeglin, J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
605–674, Chapter I.
