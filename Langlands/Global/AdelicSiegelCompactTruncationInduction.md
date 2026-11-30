# The per-compact truncation estimate with Siegel coverings, and the induction on the rank

`CompactTruncationEstimateStatement` (module
`Langlands.Global.AdelicCompactTruncationEstimateReduction`) is the
characteristic-to-regularized comparison for every compact `K` satisfying the
predicates listed there, every compact factors `C`, base point `T₀` and family
`vol` of coroot Haar weights, assuming that the characteristic regions of these
data cover the norm-one quotient. It is a derived strengthening of Delorme,
*On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, Theorem 7.1, pp. 25–26, which fixes a compact in good position with
respect to the minimal Levi subgroup (§2, p. 5).

This module states the same comparison under a stronger covering hypothesis on
`C` and `T₀`: the Siegel sets of every standard parabolic cover `G(𝔸)`. It proves
that this version implies `EisensteinTemperedTruncationEstimateStatement`, states
its inductive step for proper sources, and proves that the inductive step
implies the version, by strong induction on the number of simple relative roots.
It does not prove the inductive step.

## Data

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of
finite type, with affine structure morphism, and `fam` a standard parabolic
family of `G`. Its fields provide the connected reductivity of `G`
(`fam.connectedReductive`), the maximal split torus `fam.i` (`fam.maximalSplit`),
the generic cocharacter `fam.ν` (`fam.generic`), relative root reflection data
(`fam.coroots`), and for a subgroup `K` with Iwasawa coverage
`hK : IsIwasawaCompact (fam.p fam.bot) K` the Iwasawa coverage for the standard
minimal parabolic (`fam.isIwasawaCompact_standardBot hK`) and the bijectivity of
restriction of rational characters to the torus
(`fam.bijective_restrictToTorus_bot`). For a standard index `Q`,
`M_Q = fam.M Q` is the standard Levi subgroup. The module registers as local
instances that `M_Q` is affine (`fam.affineM Q`), locally of finite type
(`fam.finiteTypeM Q`) and has affine structure morphism (from the connected
reductivity of the Levi). The family `fam.intrinsicStandardFamily Q` (module
`Langlands.Global.AdelicIntrinsicStandardFamily`) is the standard parabolic
family of `M_Q` given by the maximal split torus and generic cocharacter of
`fam` inside `M_Q`; its simple relative roots are those in `Q`.

`IsSiegelCovering … C T₀` (module `Langlands.Global.ArthurSiegelSetsStatement`)
is the predicate that for every standard parabolic `P₁` of the minimal family,
with simple roots `Δ₀^{P₁}`, one has `G(𝔸) = P₁(F) S^{P₁}(T₀, ω)`. Here the
Siegel set `S^{P₁}(T₀, ω)` is `Ω_N Ω_M {a ∈ A₀(ℝ)⁰ : β(H₀(a) − T₀) > 0 for
β ∈ Δ₀^{P₁}}` times the compact subgroup of `C`, where `Ω_N` and `Ω_M` are the
two compact sets of `C`. In this module it is always applied to the data of
`fam` listed above.

## Definitions

- `fam.SiegelCompactTruncationEstimateFor`: for every subgroup `K ⊆ G(𝔸)` with
  Iwasawa coverage `hK` for the minimal parabolic, every compact factors `C` for
  the minimal parabolic, every `T₀ ∈ V fam.T` and every `vol`, assume:
  1. `K` is a maximal compact subgroup of `G(𝔸)`;
  2. the inverse image of `K` in every standard Levi subgroup `M_J(𝔸)` is a
     maximal compact subgroup of it;
  3. `K` has the positive-torus compatibility
     `IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K`;
  4. `C.compactSubgroup = K`;
  5. `C` satisfies the rational covering `ArthurTruncation.IsRationalCovering`
     (Delorme (7.1), p. 22);
  6. `IsSiegelCovering fam.connectedReductive fam.maximalSplit
     (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀`;
  7. `fam.IsTruncationHaarWeight hK vol`.

  Then `fam.TruncationEstimateAtStatement hK C T₀ vol` holds. This is the
  conclusion of `CompactTruncationEstimateStatement` for `fam`, with its
  hypothesis that the characteristic regions `fam.truncationRegion hK C T₀ T`
  cover the norm-one quotient replaced by condition 6.
- `SiegelCompactTruncationEstimateStatement` says that
  `fam.SiegelCompactTruncationEstimateFor` holds for every `F`, `G`, `fam` as
  above.
- `fam.LowerSiegelCompactTruncationEstimates` says that
  `(fam.intrinsicStandardFamily Q).SiegelCompactTruncationEstimateFor` holds for
  every standard index `Q < fam.top`.
- `SiegelCompactTruncationInductionStepStatement` says: for every `F`, `G`,
  `fam` as above, if `fam` has a simple relative root and
  `fam.LowerSiegelCompactTruncationEstimates` holds, then for every `K`, `hK`,
  `C`, `T₀`, `vol` satisfying conditions 1–7, the source statement
  `fam.TruncationEstimateAtSourceStatement hK C T₀ vol P` (module
  `Langlands.Global.AdelicCompactTruncationBaseCases`) holds for every standard
  index `P ≠ fam.top`.

## Theorems

1. `truncationRegion_covering_of_siegelCovering`: if `hK` is Iwasawa coverage
   for `K`, the compact subgroup of `C` is `K`, and condition 6 holds, then every
   point of the norm-one rational quotient lies in
   `fam.truncationRegion hK C T₀ T` for some `T`.
2. `eisensteinTemperedTruncationEstimate_of_siegelCompact`:
   `SiegelCompactTruncationEstimateStatement` implies
   `EisensteinTemperedTruncationEstimateStatement`.
3. `siegelCompactTruncationEstimate_of_inductionStep`:
   `SiegelCompactTruncationInductionStepStatement` implies
   `SiegelCompactTruncationEstimateStatement`.
4. `eisensteinTemperedTruncationEstimate_of_siegelInductionStep`:
   `SiegelCompactTruncationInductionStepStatement` implies
   `EisensteinTemperedTruncationEstimateStatement`.

## Proofs

1. `fam.truncationRegion hK C T₀ T` is by definition the characteristic region
   `characteristicRegion` of the data of `fam`. Apply
   `characteristicRegion_covering_of_siegelCovering` (module
   `Langlands.Global.AdelicSiegelCoveringTruncationData`) with the generic
   cocharacter `fam.generic`.
2. Fix `F`, `G`, `fam`. The Library theorem `fam.referenceIwasawaCompact` gives
   a maximal compact `K` with minimal Iwasawa coverage, maximal inverse images
   in all standard Levis and the positive-torus compatibility.
   `exists_siegelCovering_rationalCovering` (module
   `Langlands.Global.AdelicSiegelCoveringTruncationData`) gives compact factors
   `C` with compact subgroup `K`, the rational covering and a base point `T₀`
   with condition 6. Theorem 1 gives the covering of the norm-one quotient by
   characteristic regions, and `fam.exists_isTruncationHaarWeight hK` gives
   weights `vol` with condition 7. These data are the witnesses of
   `EisensteinTemperedTruncationEstimateStatement`, whose estimate is
   `SiegelCompactTruncationEstimateStatement` applied to them.
3. It suffices to prove `fam.SiegelCompactTruncationEstimateFor` for every `F`,
   `G`, `fam` whose set of simple relative roots has `n` elements, by strong
   induction on `n`. Fix such a family and data satisfying conditions 1–7; by
   Theorem 1 the characteristic regions cover the norm-one quotient. If there
   are no simple relative roots, `truncationEstimateAt_of_rankZero` applies.
   Otherwise, by `truncationEstimateAt_iff_forall_source` it suffices to treat
   each source `P`. For `P = fam.top`,
   `truncationEstimateAtSource_top_of_haarWeight` applies. For `P ≠ fam.top`,
   apply the inductive step. Its lower-rank hypothesis holds for each
   `Q < fam.top`: the last clause of `intrinsicStandardCompact`, applied to `hK`
   and conditions 2 and 3, says that `fam.intrinsicStandardFamily Q` has fewer
   simple relative roots than `fam`, so the induction hypothesis applies to it.
4. Theorems 2 and 3.

## Relation to the sources

Arthur fixes the compact set `ω` and the point `T₀` so that
`G(𝔸) = P₁(ℚ) S^{P₁}(T₀, ω)` for every parabolic `P₁` (J. Arthur, *A trace
formula for reductive groups I: terms associated to classes in G(ℚ)*, Duke
Math. J. 45 (1978), 911–952, §6, p. 941), and defines with these data the
characteristic functions `F^{P₁}(x, T)` of all standard parabolic subgroups.
Delorme defines a Siegel domain `s_P` for every standard parabolic `P`
(journal p. 7, (2.3)) and fixes the compact sets `Ω_N`, `Ω_{M₀}` with the
rational coverings (7.1) (p. 22). Theorem 7.1 is stated on p. 25. His proof is
by induction on `dim 𝔞₀^G` (pp. 26–33): for a proper source, Lemma 7.2 on
comparable increments (p. 26) uses the theorem for the proper standard Levi
subgroups `M_Q` (p. 29), with the base point `T_{0,M_Q} = T₀ − T_{0,Q}` (p. 23)
and the decomposition (7.23) (p. 28), and Lemmas 7.5–7.7 give the tested limit.
Condition 6 is assumed here so that a covering hypothesis of the same kind can
be supplied for the standard parabolic subgroups of these Levi subgroups when
the inductive step is proved; the derivation of that covering for the Levi
subgroups is not part of this module.
The inductive step is not proved here. Delorme's induction is on
`dim 𝔞₀^G`; the induction here is on the number of simple relative roots,
which equals `dim 𝔞₀^G` for the relative root system of `fam`.
[Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)
