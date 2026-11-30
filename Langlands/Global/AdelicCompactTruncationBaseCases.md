# The base cases of the per-compact truncation estimate

`CompactTruncationEstimateStatement` (module
`Langlands.Global.AdelicCompactTruncationEstimateReduction`) is a derived
strengthening of Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107, Theorem 7.1, pp. 25–26: the comparison for
every compact `K` satisfying the predicates listed below, every compact
factors `C`, base point `T₀` and family `vol` of coroot Haar weights
(`IsTruncationHaarWeight`, module `Langlands.Global.AdelicTruncationHaarWeight`).
Delorme fixes a compact in good position with respect to the minimal Levi
subgroup (§2, p. 5); the predicates admit further compacts (the reduction
module gives an example for `SL₂`). This module proves the statement in
relative rank zero, and for the full source `P = G` in every rank, for every
compact satisfying the predicates. It deduces that
`CompactTruncationEstimateStatement`, and with it
`EisensteinTemperedTruncationEstimateStatement`, follows from the case of
proper sources `P ≠ G` in positive rank. The module does not prove that case.

## Fixed data

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of
finite type, with affine structure morphism, and `fam` a standard parabolic
family of `G`. The family contains the connected reductivity of `G`, the
maximal split torus `fam.T`, the generic cocharacter `fam.ν`, the relative
coroots, and the minimal and full standard parabolics `fam.bot`, `fam.top`.
`K ⊆ G(𝔸)` is a subgroup with Iwasawa coverage `P₀(𝔸) K = G(𝔸)` for
`P₀ = fam.p fam.bot` (`hK`). `C` is compact factor data for the unipotent
radical and Levi subgroup of `P₀`, and `T₀ ∈ V fam.T`.

The admissibility premises used below are:

- (K) `K` is a maximal compact subgroup of `G(𝔸)` (`IsMaximalCompactSubgroup`);
- (C1) `C.compactSubgroup = K`;
- (C2) `C` satisfies the rational covering `ArthurTruncation.IsRationalCovering`
  (Delorme (7.1), p. 22);
- (C3) every point of the norm-one rational quotient `G(F)\G(𝔸)¹` lies in the
  characteristic region `fam.truncationRegion hK C T₀ T` of some `T`;
- (W) `fam.IsTruncationHaarWeight hK vol`: each `vol Q` is positive and the
  relative coroot Iwasawa coordinates of `Q` carry `vol Q` times the coroot
  product measure to Haar measure on `G(𝔸)¹`.

## Definitions

- `fam.TruncationEstimateAtSourceStatement hK C T₀ vol P` is the part of
  `fam.TruncationEstimateAtStatement hK C T₀ vol` for one standard source
  `P`: the same text, with `P` fixed instead of quantified after the closed
  matrix embedding `rho`.
- `ProperSourceCompactTruncationEstimateStatement` says: for every `F`, `G`,
  `fam`, `K`, `hK`, `C`, `T₀`, `vol` as above, if `fam` has a simple relative
  root, (K) holds, the inverse image of `K` in every standard Levi subgroup
  `M_J(𝔸)` is a maximal compact subgroup of it, `K` has the positive-torus
  compatibility
  `IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K`, and
  (C1), (C2), (C3), (W) hold, then
  `fam.TruncationEstimateAtSourceStatement hK C T₀ vol P` holds for every
  standard index `P ≠ fam.top`.

## Theorems

1. `truncationEstimateAt_of_rankZero`: if `fam` has no simple relative roots,
   then (K), (C1), (C2), (C3) and (W) imply
   `fam.TruncationEstimateAtStatement hK C T₀ vol`.
2. `truncationEstimateAt_iff_forall_source`:
   `fam.TruncationEstimateAtStatement hK C T₀ vol` holds if and only if
   `fam.TruncationEstimateAtSourceStatement hK C T₀ vol P` holds for every
   standard index `P`.
3. `truncationEstimateAtSource_top_of_fullSource`:
   `fam.FullSourceTruncationEstimateAtStatement hK C T₀ vol` (module
   `Langlands.Global.AdelicCanonicalFullSourceTruncationEstimate`) implies
   `fam.TruncationEstimateAtSourceStatement hK C T₀ vol fam.top`.
4. `truncationEstimateAtSource_top_of_haarWeight`: if `fam` has a simple
   relative root, then (K), (C1), (C2), (C3) and (W) imply
   `fam.TruncationEstimateAtSourceStatement hK C T₀ vol fam.top`.
5. `compactTruncationEstimate_of_properSource`:
   `ProperSourceCompactTruncationEstimateStatement` implies
   `CompactTruncationEstimateStatement`.
6. `eisensteinTemperedTruncationEstimate_of_properSource`:
   `ProperSourceCompactTruncationEstimateStatement` implies
   `EisensteinTemperedTruncationEstimateStatement`.

## Proofs

1. The proof is that of the Library's
   `eisensteinTemperedTruncationEstimateRankZero` (module
   `Langlands.Global.AdelicRankZeroTruncationEstimate`), run for the given
   `K`, `C`, `T₀` instead of the ones chosen there, and with the given
   weights. Its private lemmas are restated here. With no simple relative
   roots every standard index is `fam.top`, the norm-one quotient of the full
   Levi subgroup is compact, and the characteristic inequalities do not
   depend on the truncation vector. So (C3) makes every characteristic
   region the whole norm-one quotient. By `characteristicRegion_compact`,
   which uses (C1) and (C2), this quotient is compact. The full Levi
   embedding is an isomorphism; `normOneQuotientIsoHaar` gives `c > 0`
   such that the induced map of norm-one quotients carries the Haar measure
   of the full Levi quotient to `c` times that of `G`. Evaluating at the
   whole quotient gives the mass identity `dm(univ) = c · dg(univ)`, and
   `top_eq_inv_of_isTruncationHaarWeight` with (W) gives `vol fam.top = c⁻¹`.
   By `topEisensteinContinuation`, which uses (K), the function `E` is the
   twist of `φ` by the height power at every parameter, and it is its own
   weak constant term at imaginary parameters. On norm-one points the height
   power is `1`. So at a central translate `z` the full quotient integral of
   `E(λ)` against `Φ` is `exp(ℓ_z(λ))` times a fixed integral, with `ℓ_z` a
   complex linear functional; the integrand is continuous on the compact
   quotient, hence integrable. The expansion is the constant polynomial `c`
   times this integral, with exponent `0`; the transport identity
   (right translation by `K` and the measure identity) gives the expansion
   relation. The regularized pairing is `vol fam.top · c` times the
   integral, which is the integral itself. The characteristic pairing is the
   same integral, so the error is zero for every `T`, `z` and parameter.
2. Both sides have the same premises in a different order; each direction
   introduces them and applies the hypothesis.
3. The chart `x ↦ (x_j · i)_j` of `TruncationEstimateAtStatement` equals
   `imaginarySlice`, `x ↦ (i · x_j)_j`, by commutativity of multiplication.
   After this substitution, the premises of the full-source statement are
   among those of the source statement; the domain `DE` and the meromorphy
   premise are not used. The conclusions agree except for the additional
   clause of the full-source statement that the generic set is the whole
   space, which is dropped.
4. Theorem 3 applied to `fullSourceTruncationEstimate_of_haarWeight`.
5. Given the data and premises of `CompactTruncationEstimateStatement`: if
   `fam` has no simple relative roots, theorem 1 applies. Otherwise, by
   theorem 2 it suffices to treat each source `P`. For `P = fam.top`
   theorem 4 applies, and for `P ≠ fam.top` the hypothesis applies.
6. Theorem 5 and `eisensteinTemperedTruncationEstimate_of_compact`.

## Relation to the source

Delorme proves Theorem 7.1 by induction on `dim 𝔞₀^G`, pp. 26–33. The cases
covered here are rank zero and `P = G`. In both, the Eisenstein series is
the twist of `φ` and the regularized pairing reduces to the full-group term.
The weights are the coroot Haar weights at every standard parabolic, which
correspond to Delorme's `C_Q` (beginning of §7, p. 22; (7.8), p. 24;
(7.9)–(7.12), p. 25). Both cases are proved here for every compact satisfying
the predicates, which need not be in good position.
