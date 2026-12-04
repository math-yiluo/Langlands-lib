# Casselman's criterion on a local cover of GL: sufficiency

Module `Langlands.Covering.KazhdanPatterson.CoverCasselmanSufficiency`.

Let `σ` be a central two-cocycle on `GL_{s+1}(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field with `(n : F) ≠ 0`. Let `D` be an open local splitting, which gives the extension `G̃ = σ.Extension` its topology, and let `ϖ` be a uniformizing element. For a simple root `a`, write `Ñ_a = kpStandardUnipotent σ D hn (univ.erase a)` and `M̃_a = kpStandardLevi σ (univ.erase a)` for the lifted radical and the covered Levi of the maximal standard parabolic of `a`. Write `z_a = kpFundamentalCentral σ ϖ a` for the central element of `M̃_a` lying over `diag(ϖ ^ n, …, ϖ ^ n, 1, …, 1)`.

## Declarations

- `kpIntegralSubgroup_eq_comap`, `isOpen_kpIntegralSubgroup`, `isCompact_kpIntegralSubgroup` and `kpIntegralOpenSubgroup`: the preimage of the integral matrices is a compact open subgroup of the cover.
- `kpFundamentalCentral_commute_borel` and `kpLatticeHom_commute`: the central fundamental elements, and hence all lattice elements, commute with the preimage `kpStandardLevi σ ∅` of the diagonal torus.
- `kpFundamentalCentral_mem_center` and `kpStandardLevi_le_normalizer`: `z_a` is central in `M̃_a`, and the covered Levi normalizes its lifted radical.
- `kpCasselmanWeight σ D hn ϖ a` is the inverse of `HaarModulus.closedNormalizerCharacter` of `Ñ_a` at `z_a`.
- `KPStrictJacquetExponents σ D hn ϖ A` is the hypothesis that for every simple root `a` and every central exponent `χ` (`IsCentralExponent`) of the normalized Jacquet module `Aubert.General.normalizedJacquetFunctor Ñ_a M̃_a` of `A`, one has `‖χ z_a‖ < 1`.
- `kpLattice_coefficientBound`: for an admissible smooth representation `A` with this hypothesis and every smooth functional `φ` and vector `w`, there are radii `a i > 0` with `a i ^ 2 * kpCasselmanWeight σ D hn ϖ i < 1` and a constant `C > 0` such that `‖φ (A (kpLatticeHom σ ϖ q) w)‖ ≤ C * ∏ i, a i ^ q i` for all `q`.
- `kpSquareIntegrable_of_strictJacquetExponents`: an admissible smooth representation `A` of the cover with a unitary central character (`UnitaryCentralCharacter`) satisfying `KPStrictJacquetExponents` is square integrable modulo the center (`IsSquareIntegrableModCenter`) for every Haar measure on `G̃ / Z(G̃)` with its Borel structure.
- `kp_isUnitarizable_of_squareIntegrable`: an irreducible smooth representation of the cover that is square integrable modulo the center for every Haar measure on `G̃ / Z(G̃)` is unitarizable (`IsUnitarizable`).

## Proofs

The integral preimage is open as the preimage of the open principal level zero under the continuous projection. It is compact because the projection has finite kernel (`LocalSplitData.isCompact_preimage`).

For the coefficient bound, choose a good lifted level inside the stabilizers of `w` and `φ` (`exists_isKPGoodLevel_subset`). Apply the published `haarNormalizedLatticeCoefficientBound` with the following data:
- the Borel data `kpStandardUnipotent σ D hn ∅`, `kpStandardLevi σ ∅` and the lifted lower unipotent group, for which the good level factorizes (`IsKPGoodLevel.factor`);
- the lattice homomorphism `kpLatticeHom σ ϖ`, whose elements lie over Borel block scalar matrices with decreasing exponents, so they contract the upper part of the level, expand the lower part (`IsKPGoodLevel.conj_mem_inf_unipotent`, `IsKPGoodLevel.inv_conj_mem_inf_opposite`) and commute with the torus preimage;
- for each simple root `a`, the triple `Ñ_a`, `M̃_a` and the lifted opposite radical, with the central element `z_a`, its Iwahori contraction data (`IsKPGoodLevel.kpFundamentalCentral_isIwahoriContraction`, `hasIwahoriContractionBasisAt_kpFundamentalCentral`), and the strict exponent hypothesis.

For the main theorem, `exists_kpCartanCover` writes every element of the cover as `k₁ * kpLatticeHom σ ϖ q * t * k₂ * z` with `k₁, k₂` in the integral preimage, `t` in a finite set and `z` central. The volume bound for the double cosets comes from `latticeCentralQuotientVolume`, applied to the integral preimage, a good lifted level inside it and the integral lattice homomorphism `kpLatticeHomZ σ ϖ`. Its ray bounds are `IsKPGoodLevel.doubleCosetIndex_kpFundamentalCentral`. The coefficient bound on these double cosets comes from `compactTranslateLatticeBound` applied to `kpLattice_coefficientBound`. The published assembly `cartanLatticeL2` then gives square integrability modulo the center.

For unitarizability, the cover is unimodular (`kpCover_modularCharacter`), so a Haar measure on `G̃ / Z(G̃)` is right invariant (`Haar.centralQuotient_isMulRightInvariant`). The cover has a basis of compact open subgroups at the identity (`Aubert.General.compactOpenCofinal_of_nonarchimedean`). The published `squareIntegrableUnimodularUnitarity` then integrates products of coefficients of a nonzero smooth functional over `G̃ / Z(G̃)` and gives an invariant positive definite Hermitian form.

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Theorem VII.1.2 (Casselman's criterion) and its proof, printed pp. 221–224, for reductive groups. Kaplan and Szpruch, *A note on the representation theory of central extensions of reductive p-adic groups*, §3, printed pp. 4366–4369, explain how the basic representation theory of reductive p-adic groups, including Hecke algebras, Jacquet functors and the support of matrix coefficients, extends to finite central extensions. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10, printed p. 1081, use Renard's VII.1.3, whose proof applies this criterion, for the covers of `GL_r`. The module proves the sufficiency half for the covers of `GL_{s+1}` by the lattice and volume estimates above. The hypothesis is phrased through the central fundamental elements of the maximal standard parabolics.

The unitarizability of irreducible square-integrable representations is the integral argument of Casselman, *Introduction to the theory of admissible representations of p-adic reductive groups* (draft of 1 May 1995), §2.5, Proposition 2.5.4, printed p. 29, which the Library proves for unimodular groups with compact open subgroups at the identity (`squareIntegrableUnimodularUnitarity`). Renard uses it in the proof of VII.1.3, printed p. 225, where a square-integrable subrepresentation is in particular unitary.
