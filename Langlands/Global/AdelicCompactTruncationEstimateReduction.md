# The per-compact form of the truncation estimate

`EisensteinTemperedTruncationEstimateStatement` (module
`Langlands.Global.AdelicEisensteinTemperedTruncationEstimate`) is Delorme,
*On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, Theorem 7.1, pp. 25–26. For each standard family it asserts that
there exist a compact `K`, compact factors `C`, a base point `T₀` and positive
weights `vol` such that the comparison of the characteristic pairing with
the regularized pairing holds. This module states the comparison for every
choice of these data satisfying the displayed predicates, with each weight
fixed by a Haar measure identity, and proves that this form implies the
existential statement. The per-compact statement is a derived strengthening
of Theorem 7.1, not a statement of the source: the section *Scope* below
explains how its compact quantifier is broader than the compact of the
source.

## Definitions

Throughout, `F` is a number field, `G` an affine group scheme over `Spec F`,
locally of finite type, with affine structure morphism, and `fam` a standard
parabolic family of `G`. The family contains the connected reductivity of
`G`, the maximal split torus `fam.T` with embedding `fam.i` and generic
cocharacter `fam.ν`, the relative coroots, and the minimal and full standard
parabolics `fam.bot` and `fam.top`. `K ⊆ G(𝔸)` is a subgroup with Iwasawa
coverage `P₀(𝔸) K = G(𝔸)` for `P₀ = fam.p fam.bot` (`hK : IsIwasawaCompact`).

- `fam.IsTruncationHaarWeight hK vol` (module
  `Langlands.Global.AdelicTruncationHaarWeight`) says that every `vol Q` is
  positive and that the relative coroot Iwasawa coordinates of `Q` carry
  `vol Q` times the relative coroot product measure of `Q` to Haar measure on
  `G(𝔸)¹`. These weights correspond to Delorme's `C_Q = vol(𝔞_Q^G / L_Q)`
  (beginning of §7, p. 22; (7.8), p. 24; (7.12), p. 25) in the Library's
  normalization of Haar measures; that module explains the comparison.
- `fam.TruncationEstimateAtStatement hK C T₀ vol` is the conclusion of
  `EisensteinTemperedTruncationEstimateStatement` after its choice of
  `K`, `C`, `T₀`, `vol` and its seven conditions on them: the universally
  quantified part from the closed matrix embedding `rho` onward, copied word
  for word, for the given data.

## Statements

`CompactTruncationEstimateStatement` says: for every `F`, `G`, `fam` as above,
every subgroup `K` with Iwasawa coverage `hK` for `P₀`, every compact factor
data `C` for the unipotent radical and Levi subgroup of `P₀` (the standard
index `∅`), every `T₀ ∈ V fam.T` and every family `vol`, if

1. `K` is a maximal compact subgroup of `G(𝔸)` (`IsMaximalCompactSubgroup`),
2. for every standard index `J`, the inverse image of `K` in the Levi
   subgroup `M_J(𝔸)` is a maximal compact subgroup of it,
3. `K` has the positive-torus compatibility
   `IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K`,
4. `C.compactSubgroup = K`,
5. `C` satisfies the rational covering condition
   `ArthurTruncation.IsRationalCovering C` (Delorme (7.1), p. 22),
6. every point of the norm-one rational quotient `G(F)\G(𝔸)¹` lies in the
   characteristic region `fam.truncationRegion hK C T₀ T` of some `T`, and
7. `fam.IsTruncationHaarWeight hK vol`,

then `fam.TruncationEstimateAtStatement hK C T₀ vol` holds. Conditions 1–6
are the conditions that `EisensteinTemperedTruncationEstimateStatement`
imposes on its chosen `K`, `C`, `T₀`; condition 7 replaces its condition
`∀ Q, 0 < vol Q` by the Haar measure identity, which implies it.

## Scope

Delorme fixes a good maximal compact subgroup `K` of `G(𝔸)` in good position
with respect to the minimal Levi subgroup `M₀` (§2, p. 5), and his proof of
Theorem 7.1 uses the partition (7.6) (p. 24), whose source is Arthur,
*A trace formula for reductive groups I*, Duke Math. J. 45 (1978), Lemma 6.4,
pp. 941–942, under the hypotheses on the compact in Arthur's §1 (p. 917).
Conditions 1–3 do not imply good position. For `SL₂` over `ℚ` with the upper
triangular Borel subgroup and the diagonal torus, let `u` be the upper
unipotent matrix with entry `1`, and take `u SO(2) u⁻¹` at the real place and
`SL₂(ℤ_p)` at every finite place. Since `u` lies in the Borel subgroup, the
Iwasawa decomposition holds. The intersections with the diagonal torus and
with the Borel subgroup at the real place are `{±1}`, which is maximal compact
in the real diagonal torus and central. So conditions 1–3 hold. But the Lie
algebra of `u SO(2) u⁻¹` is spanned by the matrix with rows `(1, −2)` and
`(1, −1)`, whose trace pairing with `diag(1, −1)` is `2`. So it is not
orthogonal to the Lie algebra of the diagonal torus, as Arthur's condition
(iii) requires. For such compacts `CompactTruncationEstimateStatement` asserts
more than Theorem 7.1. A proof must extend Delorme's argument to them, and
this module does not provide one.

## Theorem

- `eisensteinTemperedTruncationEstimate_of_compact`:
  `CompactTruncationEstimateStatement` implies
  `EisensteinTemperedTruncationEstimateStatement`.

## Proofs

`eisensteinTemperedTruncationEstimate_of_compact`. Given `F`, `G`, `fam`:

- `referenceIwasawaCompact` (module
  `Langlands.Global.AdelicReferenceIwasawaCompact`) gives a subgroup `K` with
  parabolic Iwasawa coverage for the minimal index of `fam`, maximal compact
  inverse images in all standard Levi subgroups, and positive-torus
  compatibility. The first property provides maximality of `K` in `G(𝔸)` and
  the Iwasawa coverage `hK` for `P₀`.
- `ArthurTruncation.characteristicRegion_covering` (module
  `Langlands.Global.AdelicCharacteristicRegionCovering`), applied to the
  connected reductivity, maximal split torus, coroots and generic cocharacter
  of `fam`, to the Iwasawa coverage of `K` for the standard minimal parabolic
  (`fam.isIwasawaCompact_standardBot hK`) and to the bijectivity of the
  restriction of characters to the torus at `fam.bot`, gives `C` and `T₀`
  with `C.compactSubgroup = K`, the rational covering (7.1), and the covering
  of `G(F)\G(𝔸)¹` by characteristic regions.
- `exists_isTruncationHaarWeight` (module
  `Langlands.Global.AdelicTruncationHaarWeight`) gives `vol` with
  `fam.IsTruncationHaarWeight hK vol`; its positivity clause gives
  `∀ Q, 0 < vol Q`.

These data satisfy conditions 1–7, so the hypothesis gives
`fam.TruncationEstimateAtStatement hK C T₀ vol`, which is the remaining
conjunct of `EisensteinTemperedTruncationEstimateStatement` for them.

The module does not prove `CompactTruncationEstimateStatement`.
