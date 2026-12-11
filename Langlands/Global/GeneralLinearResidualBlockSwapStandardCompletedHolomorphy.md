# Holomorphy of the completed normalized block swap on the closed right half-plane

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator `M(w, λ)` for the interchange of two cuspidal blocks is
written as `r(w, λ) N(w, λ)`. Here `r` is a normalizing scalar built from completed Rankin–Selberg
L-functions and epsilon factors, and `N` is the product of the local normalized operators.
Proposition I.10 (p. 639) states that for an irreducible unitary representation of the Levi
subgroup the local normalized operator is holomorphic wherever `Re(s_i − s_j)` exceeds a
negative bound. The local components of a cuspidal representation with unitary central character
are unitary, so the local operators, and hence `N`, are holomorphic for `Re s ≥ 0`. So the
quotient `M / r` is holomorphic there.

This module proves this for the interchange of the two blocks of `GL_{r+1} × GL_{t+1}` inside
`GL_{r+t+2}`, at the standard archimedean pair blocks. In Lean, `M / r` is the completed
normalization `standardBlockSwapCompletedNormalizedValue` of the module
`GeneralLinearResidualBlockSwapStandardCompletedNormalization`. Holomorphy is stated as
"removable singularities only": the functions involved are defined pointwise as quotients, so
at a point where a denominator vanishes their value is a junk value, but near the point they
agree with an analytic function.

The local holomorphy of the normalized operators is not proved here. The theorems take it as
the hypothesis `BlockSwapLocalHolomorphyInputs` of the module
`GeneralLinearResidualBlockSwapLocalNormalizedHolomorphy`, together with unitary central
characters of the two cuspidal realizations.

## Setting

As in `GeneralLinearResidualBlockSwapStandardCompletedNormalization`: `F` is a number field with
compact adele quotient, and `T`, `T'` are cuspidal realizations of `GL_{r+1}` and `GL_{t+1}`.
`D`, `Dd` are spectral presentations of `T` and of the contragredient realization
`dualRealization T'`. `S` is a finite set of finite places. The hypotheses `hT` and `hT'` state
that `T` and `dualRealization T'` have unitary central characters (`HasUnitaryCentralCharacter`).

## Removable singularities of the global normalized value

`exists_analyticAt_eventuallyEq_standardBlockSwapGlobalNormalizedValue D Dd hloc hT hT' hR hC e₀
e₁ S hI₀ hA₀ hI₁ hA₁ ψv ν L ε Q₀ Q hQ P a hP μS μ cf κ g Λ f_fin f_inf z₀ hz₀` has these
hypotheses:

- `BlockSwapLocalHolomorphyInputs` (`hloc`), and unitary central characters of `T` and
  `dualRealization T'` (`hT`, `hT'`);
- `bR`, `bC` are place parameters of `T`, and `bR'`, `bC'` are place parameters of
  `dualRealization T'` (`hR`, `hC`); the archimedean blocks are the standard pair blocks
  `standardPairBlocks bR bR' bC bC' hbC hbC'`, with linear isomorphisms `e₀`, `e₁` onto the place
  density models;
- the local components of `D` and `Dd` at the places of `S` are irreducible and admissible
  (`hI₀`, `hA₀`, `hI₁`, `hA₁`);
- `Q` is a finite normalized presentation with unnormalized presentations `Q₀` and local factors
  `L`, `ε` for the characters `ψv` and self-dual measures `ν`
  (`IsFiniteBlockSwapNormalizedPresentation`, `hQ`);
- every `P i` is a normalized presentation of the archimedean normalized operator for the
  standard parameter system `standardPlaceSystem i` and the unit `a i` (`hP`);
- `0 ≤ Re z₀` (`hz₀`).

The local Haar measures, the constants, the point `g` and the flat data are arbitrary. The
conclusion is that there is a function `G` analytic at `z₀` that agrees with
`s ↦ blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf` on a punctured
neighbourhood of `z₀` (`=ᶠ[𝓝[≠] z₀]`).

### Proof

This is `exists_analyticAt_eventuallyEq_blockSwapGlobalNormalizedValue` of the module
`GeneralLinearResidualBlockSwapGlobalNormalizedHolomorphy`. Its remaining hypotheses are
discharged as follows:

- the blocks of the standard pair blocks are irreducible admissible
  (`realStandardPairBlocks_isIrreducibleAdmissible`,
  `complexStandardPairBlocks_isIrreducibleAdmissible`), which gives the admissibility of the
  permuted blocks;
- any two choices of Langlands parameters of the standard pair blocks give the same
  normalizing factors (`standardPairBlocks_normalizingFactors_eq`);
- all local normalized operators are holomorphic at `z₀`
  (`isBlockSwapLocalNormalizedHolomorphicAt_of_nonneg`, from `hloc`, `hT`, `hT'` and
  `0 ≤ Re z₀`).

## Removable singularities on the closed right half-plane

`HasRemovableSingularitiesOnClosedRightHalfPlane f`, for `f : ℂ → ℂ`, is the proposition that for
every `z₀` with `0 ≤ Re z₀` there is a function `G` analytic at `z₀` with `f =ᶠ[𝓝[≠] z₀] G`.
That is, `f` agrees near each point of the closed right half-plane, off the point itself, with a
function holomorphic at that point. Nothing is required of the value `f z₀`.

## Main theorem

`blockSwapCompletedNormalizedValue_removableSingularities_standard D Dd hloc hT hT' e S hD hP₂ hDd
hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μS hμS μ aR aC` has the hypotheses of
`blockSwapCompletedNormalizedValue_meromorphicEq_standard`, together with `hloc`, `hT` and `hT'`
as above. Its conclusion is that of `blockSwapCompletedNormalizedValue_meromorphicEq_standard`
with one more conjunct in the innermost statement. In outline:

- there are place parameters `bR`, `bC` of `T`, `bR'`, `bC'` of `dualRealization T'` and `esR`,
  `esC` of `T'`, block models `e₀`, `e₁` of the standard pair blocks and parameters `dR`, `dC`;
- for every meromorphic completed pair L-function `Λ` with archimedean factor
  `archimedeanPairProduct bR esR bC esC` and every partial pair L-function `L` of `D` and `P₂`,
  there are normalized presentations `Q` (finite places, with unnormalized `Q₀`) and `P`
  (infinite places, with unnormalized `P₀`) with the listed properties, nonzero constants `cf`,
  positive measure ratios `κ` and an abscissa `a₁` beyond which the presentations are regular;
- there are a nonzero constant `κ₀` and an abscissa `σ` such that for every `g` in
  `standardCompactPoints F N` there are flat data and a meromorphic function `M` which equals the
  block-swap integral of `φ` at `g` for `σ < Re z`, such that
  - `standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ` is equal, off a discrete set
    (`MeromorphicEq`), to `κ₀` times the global normalized value, and
  - `HasRemovableSingularitiesOnClosedRightHalfPlane
    (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ)`.

The second item is the new conjunct: the completed normalization `M / r` of the block-swap
integral has only removable singularities on `0 ≤ Re z`.

### Proof

Take the data of `blockSwapCompletedNormalizedValue_meromorphicEq_standard`. For a point `z₀`
with `0 ≤ Re z₀`, apply `exists_analyticAt_eventuallyEq_standardBlockSwapGlobalNormalizedValue`
to the same data:

- the place-parameter hypotheses are the first two components of the conjunctions for `bR`,
  `bR'` and `bC`, `bC'`;
- the irreducibility and admissibility of the local components of `D` come from the hypothesis
  `h : HasIrreducibleAdmissibleComponents D` of the factor choice `e`;
- the characters, measures and local factors at `v ∈ S` are `e.additive v`,
  `⟨e.measure v, e.measure_spec v⟩`, `e.lPolynomial v` and `e.epsilon v`, for which `Q` is a
  finite normalized presentation by the first conjunct of the data;
- the units are `standardPlaceUnits aR aC`, and each `P i` is a normalized presentation by
  `IsNormalizedPresentationWith.isNormalizedPresentation`.

This gives `G` analytic at `z₀` that agrees with the global normalized value on a punctured
neighbourhood of `z₀`. `MeromorphicEq` gives, on a punctured neighbourhood of `z₀`, that the
completed normalization equals `κ₀` times the global normalized value. So the completed
normalization agrees there with `z ↦ κ₀ * G z`, which is analytic at `z₀`.
