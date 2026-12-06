# Block induction of complex discrete series as a standard module

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard`.
Auxiliary lemmas are in the namespace
`Langlands.NormalizedIntertwining.Archimedean.LeviTensor`. The main theorem
`complexReverseInducedKernel` is in `Langlands.NormalizedIntertwining.Archimedean`.

Let `G = GL_N(ℂ)` and `K = U(N)` (`unitaryCompact ℂ N`). A complex Langlands parameter of a
block of `GL_n(ℂ)` that consists of a single character `x` forces `n = 1`. So the
discrete-series blocks of the complex parameter system are characters of `GL_1(ℂ)`, and
every block of the block shape `B` has size `1`. Let `δ_i` be irreducible admissible blocks
with Langlands parameters `[x_i]` (`IsComplexLanglandsParameter (δ i) [x i]`), and let `s_i`
be complex parameters. Then this module shows that the block induction `I(δ, s)_K` is
`(𝔤, K)`-isomorphic to the `K`-finite functions of the complex standard module
`complexStandardModule N ds`. This standard module is the principal series of the list `ds`
of the characters `x_i ⊗ |·|_ℂ^{s_i}`, where `|z|_ℂ = ‖z‖²`.

This is the complex counterpart of module `LeviRealStandard`, and it has the same
origin (inducing in stages, used implicitly by Moeglin–Waldspurger 1989, Chapter I). With
the Library's kernel property of intertwiners between a Langlands-ordered complex standard
module and the standard module of the reversed list (`complexReverseIntertwinerKernelReduction`,
module `ComplexReverseIntertwinerTied`), it proves `ReverseInducedKernelFor ℂ
complexParameterSystem` (module `ReverseInducedKernel`). Module `ReverseInducedKernelProof`
combines it with `realReverseInducedKernel` into `ReverseInducedKernelStatement`.

Here a `(𝔤, K)`-map is a member of `HarishChandraPair.coefficientIntertwiners`.

## Statements

Lists of twisted characters (for `x : Fin c → ComplexCharacterData`, `s : Fin c → ℂ`):

- `complexTwistedList x s`: the list of the characters with the weight of `x_i` and exponent
  `exponent(x_i) + s_i`, that is `x_i ⊗ |·|_ℂ^{s_i}`.
- `character_complexTwist`: the value of that character at `z ∈ ℂˣ` is
  `x(z) · (‖z‖^2)^c`, where `2 = dim_ℝ ℂ`.
- `start_of_size_one`, `length_of_size_one`: if every block of `B` has size `1`, then block
  `i` starts at position `i` and `B.length = N`.
- `length_complexTwistedList`: under the same hypothesis the twisted list has length `N`.
- `complexPositionCharacter_twistedList`: if every block has size `1`, then at the position
  `B.indexEquiv ⟨i, a⟩` the inducing character of `complexTwistedList x s` is the character
  of `[x i]` at `a` times `(‖z‖^2)^{s_i}`. This is the hypothesis `hχ` of the block-transfer
  lemmas.
- `complexTwistedList_revPerm`: reversing the characters and parameters reverses the twisted
  list.
- `isComplexLanglandsOrdered_twistedList`: if every `x_i` has exponent with real part `0`
  and `Re s_i` is antitone, then `complexTwistedList x s` is Langlands-ordered.

Block isomorphisms:

- `coe_rightTranslation_of_isComplexStandardIntertwining`,
  `coe_rightDerivative_of_isComplexStandardIntertwining`: the two clauses of
  `IsComplexStandardIntertwining` for a map into a block, written as identities of functions
  on `GL_n(ℂ)`.
- `exists_complexBlockEquiv b x hb hx`: an irreducible admissible block `b` of `GL_n(ℂ)` with
  Langlands parameter `[x]` is isomorphic to the `K`-finite functions of
  `complexStandardModule n [x]`. The isomorphism is a linear isomorphism `E` that satisfies
  `IsComplexStandardIntertwining`.

Block induction as a standard module:

- `exists_complexInducedEquiv δ s x hδ hx ds hds`: for irreducible admissible blocks `δ_i`
  with Langlands parameters `[x_i]` and `ds = complexTwistedList x s`, there is a linear
  isomorphism `e` from the `K`-finite functions of `complexStandardModule N ds` onto
  `I(δ, s)_K`, and `e` is a `(𝔤, K)`-map from `(complexStandardRep N ds,
  complexStandardLie N ds)` to `(inducedRep δ s, inducedLie δ s)`.

Intertwiners to the reversed block induction:

- `isComplexStandardIntertwining_of_mem`: a `(𝔤, K)`-map between the `K`-finite functions of
  two complex standard modules satisfies `IsComplexStandardIntertwining`.
- `complexReverseInducedKernel : ReverseInducedKernelFor ℂ complexParameterSystem`. Let
  `δ_i` be irreducible admissible discrete-series blocks of `GL_{n_i}(ℂ)` and let
  `Re s_1 ≥ ⋯ ≥ Re s_r`. Then every `(𝔤, K)`-map `T` from `I(δ, s)_K` to the induction of the
  reversed blocks with reversed parameters vanishes on every proper `(𝔤, K)`-submodule of
  `I(δ, s)_K`.

## Proof notes

- `complexPositionCharacter_twistedList`: since every block has size `1`, `a = 0` and the
  position is `i`. The Library's `ComplexPermutation.complexPositionCharacter_eq_get`
  identifies the character at position `i` with entry `i` of the list, and
  `character_complexTwist` evaluates it.
- `exists_complexBlockEquiv`: the parameter map `A` of `IsComplexLanglandsParameter` is
  nonzero and satisfies `IsComplexStandardIntertwining`. Its kernel is a `(𝔤, K)`-submodule
  of the standard module of `[x]`, which is irreducible by
  `complexTemperedStandardIrreducible` (a one-character list has constant exponent). So `A`
  is injective. Its range is a nonzero `(𝔤, K)`-submodule of the irreducible block `b`, so
  `A` is surjective.
- `exists_complexInducedEquiv` applies `exists_inducedEquiv` (module `LeviGKEquiv`) with
  `κ = complexCompactFactor N`, `V = complexStandardModule N ds`, block spaces the
  `K_i`-finite functions of `complexStandardModule (B.size i) [x i]`, and `E_i` from
  `exists_complexBlockEquiv`. A complex standard module is a principal series, so no Fourier
  conditions occur. Membership of block restrictions and transfers is
  `blockRestriction_mem_principalSeries` (module `LeviRestriction`) and
  `TransferData.transfer_mem_principalSeries` (module `LeviTransferPrincipalSeries`). The
  stability hypotheses are the Library's `rightTranslation_mem_principalSeries`,
  `rightDerivative_mem_principalSeries` and their `K`-finite versions for complex standard
  modules (`PrincipalSeriesStability`).
- `complexReverseInducedKernel`: each `δ_i` has a parameter `[x_i]` whose exponent has real
  part `0`, from `IsDiscreteSeriesBlock`, so every block has size `1`.
  `exists_complexInducedEquiv` gives `e₁` for `(δ, s)` and `e₂` for the reversed data, whose
  twisted list is the reverse of `ds` (`complexTwistedList_revPerm`). The list `ds` has
  length `N` and is Langlands-ordered. So the Library's
  `complexReverseIntertwinerKernelReduction`, applied to the proved input
  `complexTemperedStandardIrreducible`, says that every `(𝔤, K)`-map from the standard module
  of `ds` to that of its reverse vanishes on every proper `(𝔤, K)`-submodule.
  `le_ker_of_linearEquiv` (module `LeviGKEquiv`) carries this along `e₁` and `e₂` to `T` and
  `W`.

## Reference

C. Moeglin, J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
605–674, Chapter I.
