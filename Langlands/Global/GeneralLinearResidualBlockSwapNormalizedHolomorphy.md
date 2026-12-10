# Holomorphy of the normalized block-swap sum

In the global normalization of the block-swap constant term (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989): the normalization is defined in §I.1, p. 607, and used in the proof of Lemma III.1), the unnormalized global intertwining operator is a product of normalizing scalars and normalized local operators. The normalized local operators are holomorphic. The module `GeneralLinearResidualBlockSwapNormalizedFactorization` proves the factorization `blockSwapArchimedeanIntegral_normalized`. Its last factor is the flat normalized sum `blockSwapFlatNormalizedSum e₀ e₁ D Dd S (finiteBlockSwapNormalizedValues D Dd S Q) (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin f_inf`. This module proves that this sum is an entire function of `s` whenever the families `Q v` and `P i` are normalized presentations.

A family `x : ℂ → M` is an *entire combination* (`IsEntireCombination`, module `JointTransportEntireCoefficients`) if `x z = ∑_k h k z • w k` for finitely many fixed vectors `w k` and entire functions `h k`.

## Definitions

- `IsFiniteBlockSwapNormalizedPresentation D Dd S ψv ν L ε Q₀ Q`: for every place `v ∈ S`, the rational families `Q₀ v` and `Q v` of operators of the interchange `swap 0 1` of the two blocks of the local factors of `D` and `Dd` at `v` (read for the canonical topology of `padicField v`) satisfy `IsNormalizedPresentationWith (padicField v) (ψv v) (ν v) (swap 0 1) blocks (L v) (ε v) (Q₀ v) (Q v)`. Here `ψv v` is a unitary additive character, `ν v` its self-dual Haar measure, `L v` polynomials and `ε v` the `ε`-data. That is, `Q₀ v` presents the unnormalized and `Q v` the normalized operator, normalized by the local factors given by `L v` and `ε v`.

## Results

### The finite places

- `padicNormalizedValue_isEntireCombination_of_flat` (**normalized values on flat families**). Hypotheses:
  - `P₀`, `P₁` are smooth representations of `GL_{r+1}` and `GL_{t+1}` over the completion at a finite place `v`, smooth for the canonical topology of `padicField v`;
  - the two blocks `Classification.twoBlockFactors` of the pair have central characters `ω i` (`Classification.HasScalarCharacter`);
  - `Q₀`, `Q` are rational families of operators of the interchange `swap 0 1` of the two blocks, with the certificate `IsNormalizedPresentationWith (padicField v) ψv ν (swap 0 1) blocks L e Q₀ Q`, for a unitary additive character `ψv`, its self-dual Haar measure `ν`, polynomials `L` and `ε`-data `e`;
  - `f z` is a flat family of vectors in Shahidi's source spaces (`IsFlatShahidiSourceFamily`), and `y` is a point of the local group.

  Conclusion: `z ↦ padicNormalizedValue v P₀ P₁ h₀ h₁ Q z y (f z)` is an entire combination.
- `padicNormalizedValue_flatShift_isEntireCombination` (**normalized values on flat shifts**). If the local components of `D` and `Dd` at a finite place `v` are irreducible and admissible, and `Q₀`, `Q` are as above for the local factors of `D` and `Dd` at `v`, then for every source vector `f₀` at the parameter `0` and every `y`, `z ↦ padicNormalizedValue v (D.localFactor v).obj (Dd.localFactor v).obj … Q z y (padicFlatShift D Dd v 0 z f₀)` is an entire combination.

### The infinite places

- `placeParameter_apply_eq_mul`: each coordinate of `placeParameter r t s` is `placeParameter r t 1 j * s`.
- `differentiable_placeParameter`: `s ↦ placeParameter r t s` is holomorphic.
- `compactRestriction_blockScalarTranslation_flatTransport`: the compact picture of the translate by the sign block scalar `swapSigns (placeField i) t` of the flat transport of `f` from `placeParameter r t 0` to `placeParameter r t s` equals the compact picture of the translate of `f`.
- `archimedeanBlockSwapNormalizedOperators_apply`: `archimedeanBlockSwapNormalizedOperators P i s x = (P i).num (placeParameter r t s) (blockScalarTranslation (swapSigns (placeField i) t) x)`.
- `hasHolomorphicCompactPictures_num_blockScalarTranslation_flatTransport`: let `P i` be meromorphic families of normalized operators of the interchange of the two blocks of `π i`, whose target blocks are admissible (`IsAdmissibleGKModule`). For `K`-finite vectors `f i` at `placeParameter r t 0`, the family `s, i ↦ (P i).num (placeParameter r t s)` applied to the sign translate of the flat transport of `f i` to `placeParameter r t s` has holomorphic compact pictures (`HasHolomorphicCompactPictures`) at the exponents `permutedParameter swapBlocks (placeParameter r t s)`.
- `hasHolomorphicCompactPictures_archimedeanBlockSwapNormalizedOperators` (**normalized archimedean operators on flat families**). Under the same hypotheses, the family `s, i ↦ archimedeanBlockSwapNormalizedOperators P i s` applied to the flat transport of `f i` to `placeParameter r t s` has holomorphic compact pictures at the exponents `permutedParameter swapBlocks (placeParameter r t s)`.

### The normalized sum

- `differentiable_blockSwapFlatNormalizedSum` (**holomorphy of the flat normalized sum**). Hypotheses:
  - the local components of `D` and `Dd` are irreducible and admissible at the places `v ∈ S`;
  - `IsFiniteBlockSwapNormalizedPresentation D Dd S ψv ν L ε Q₀ Q` holds;
  - `P i` are meromorphic families of normalized operators at the infinite places with admissible target blocks.

  Conclusion: for every `g`, all `Λ : Fin d → (⨂_{v ∈ S} PairSpace D Dd v) →ₗ PairFinite T (dualRealization T')`, all source vectors `f_fin j v` at the parameter `0` and all `K`-finite vectors `f_inf j i` at `placeParameter r t 0`, the function `s ↦ blockSwapFlatNormalizedSum e₀ e₁ D Dd S (finiteBlockSwapNormalizedValues D Dd S Q) (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin f_inf` is differentiable on `ℂ`.

## Proofs

- `padicNormalizedValue_isEntireCombination_of_flat`: `padicNormalizedValue` is by definition the normalized value `balancedNormalizedValue` of the two blocks. The three parts of the certificate are the hypotheses of `balancedNormalizedValue_flat` (module `ShahidiNormalizedEvaluation`), whose second conclusion, applied to the flat family `f` and the point `y`, writes the value as `∑_i h i z • w i` with entire `h i`.
- `padicNormalizedValue_flatShift_isEntireCombination`: the central characters of the two blocks come from `exists_hasScalarCharacter_canonRep`, applied to `D` and to `Dd`. The flat shifts are a flat family by `isFlatShahidiSourceFamily_padicFlatShift`. Then the previous result applies.
- `placeParameter_apply_eq_mul` is checked on the two coordinates, and `differentiable_placeParameter` follows coordinatewise.
- `compactRestriction_blockScalarTranslation_flatTransport`: flat transport does not change the compact picture (`compactRestriction_flatTransport`). Translation by a block scalar whose entries have absolute value `1` (`norm_swapSigns`) preserves equality of compact pictures (`compactRestriction_translateByBlockScalar_congr`).
- `archimedeanBlockSwapNormalizedOperators_apply` unfolds `openCellNumerator`, the numerator composed with the translation by `swapSigns`.
- `hasHolomorphicCompactPictures_num_blockScalarTranslation_flatTransport` is `hasHolomorphicCompactPictures_num_flat` (module `JointTransportDifferentiable`) with the holomorphic curve `placeParameter r t`. The sections are the sign translates of the flat transports, and their compact pictures are the fixed charts given by the previous lemma.
- `hasHolomorphicCompactPictures_archimedeanBlockSwapNormalizedOperators`: rewrite the family with `archimedeanBlockSwapNormalizedOperators_apply` and apply the previous result.
- `differentiable_blockSwapFlatNormalizedSum`: `blockSwapFlatNormalizedSum` is a sum of joint transports of `Λ j (⊗_v Y j v s) ⊗ ⊗_i Z j s i`. At each place of `S`, `Y j v` is the normalized value on the flat shift read through `pairFlip.symm`, an entire combination by `padicNormalizedValue_flatShift_isEntireCombination` and `IsEntireCombination.map`. At the infinite places, `Z j` has holomorphic compact pictures by the archimedean result. The exponents `permutedParameter swapBlocks (placeParameter r t s)` are holomorphic in `s`. `differentiable_sum_jointTransport_of_isEntireCombination` (module `JointTransportEntireCoefficients`), applied to the joint realization `jointPermuted swapBlocks (cuspidalJointRealization e₀ e₁)` and the components of `g` at the infinite places, gives the claim.
