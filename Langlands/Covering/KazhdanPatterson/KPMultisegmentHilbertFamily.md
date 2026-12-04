# Multisegment compatibility for the Hilbert-pairing family of covers

This module specializes the multisegment statements to the family of covers in
the multisegment classification statement `KPMultisegmentClassificationStatement`.
`F` is a nonarchimedean local field with a primitive `n`-th root of unity and
`(n : F) ≠ 0`. `H` is the Hilbert norm-residue pairing or its inverse. The cocycles
are `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, built from central
Steinberg kernels with characters `ψ s` whose torus defects are the values of
`H⁻¹`. The covers are `G s = (K s).pointwiseMul (determinantTwist H c)`. The local
notations `Kₕ` and `Gₕ` stand for these two families. The declarations are in the
namespace `Langlands.KazhdanPatterson`.

The Library module `KPFiniteBlockComparisons` supplies three inputs for this
family:

* `kpHilbertPairing_skew` and `kpHilbertPairing_radical`: `H` is skew, and `a`
  pairs trivially with every `b` exactly when `a` is an `n`-th power;
* `kpHilbertFamily_diag`: on the diagonal torus, `G s` is `torusPairing H c`;
* `kpHilbertFamilyBlockMapData`: for every block shape of positive rank, a
  comparison of the block Levi cocycle with `G s` whose cochain is identically
  one (from the finite-coefficient block formula of Banks, Levy and Sepanski).

## Block comparisons and reducibility exponents

* `kpHilbertFamily_blockComparison`: every block shape `B` of a positive rank `s`
  has a comparison with identity cochain. This is the hypothesis `hcmp` of the
  cuspidal and multisegment statements in `KPMultisegmentCoarseCompatibility`.
* `kpHilbertFamily_reducibilityExponentUnique`: every irreducible genuine
  representation of positive rank has at most one positive reducibility exponent
  (`KPReducibilityExponentUnique`). It is the Library theorem
  `kpReducibilityExponentUnique_of_leviComparison` (in `KPSegmentAlignment`) with
  the comparisons for two equal blocks.
* `kpHilbertFamily_exponent_eq`: cuspidal segments of the same rank whose bases
  are weakly equivalent have the same reducibility exponent. This is
  `KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent` (in
  `KPMultisegmentWeakLabels`) applied to the previous item.

## Enumerations and compatible characters

* `KPMultisegment.exists_precedenceOrdered_hilbertFamily`: every genuine
  multisegment `m` has an enumeration `d` of degree `m.degree` with
  `d.multisegment = m` in which no segment weakly precedes a later one
  (`IsPrecedenceOrdered`). It is the Library theorem
  `KPMultisegment.exists_precedenceOrdered_of_exponent_invariant` (in
  `KPMultisegmentPrecedenceOrder`) with `kpHilbertFamily_exponent_eq`.
* `KPMultisegmentOrdering.exists_isCompatible_hilbertFamily`: an enumeration `d`
  of positive degree has a central character `ω` with `d.IsCompatible ω`. It is
  the Library theorem `KPMultisegmentOrdering.exists_isCompatible_of_comparison`
  (in `KPMultisegmentCentralCharacters`) with the comparison for the cuspidal
  refinement `d.cuspidalShape`. The enumeration is nonempty by
  `KPMultisegmentOrdering.length_pos_of_degree_pos` (in
  `KPMultisegmentFixedOrdering`).
* `KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily`: let
  `d` and `d'` be enumerations of the same positive degree whose multisegments are
  weakly equivalent. Then `d.IsCompatible ω ↔ d'.IsCompatible ω` for every `ω`.
  By `KPMultisegmentOrdering.isCompatible_iff_scalarProduct` (in
  `KPMultisegmentScalarCompatibility`), each side says that `ω` agrees with `ε`
  on the coefficients and takes the value `scalarProduct a` of its multisegment at
  each lift `scalarPowerLift (G r) n a`. The two scalar products agree by
  `KPMultisegment.scalarProduct_eq_of_weakEquivalence`, applied with
  `kpHilbertFamily_exponent_eq` and a unit `b` of absolute value less than one
  (`exists_scalar_abs_lt_one`).
* `KPMultisegmentOrdering.exists_detTwist_of_weakEquivalence_hilbertFamily`: with
  `d` and `d'` as in the previous item, if `ω` is compatible with `d` and `ω'` is
  compatible with `d'`, then there is `χ : Fˣ →* ℂˣ` with `χ a ^ n = 1` for all
  `a` and `kpDeterminantTwistedCentralCharacter ω χ = ω'`. By the previous item
  `ω'` is compatible with `d`, and
  `KPMultisegmentOrdering.exists_detTwist_of_isCompatible` (in
  `KPMultisegmentCoarseCompatibility`) gives `χ`.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087.

* Proposition 6.10(2), printed p. 1081: a genuine irreducible cuspidal
  representation `ρ` has a unique positive `s_ρ` with `(ρ × ρν^{s_ρ})_ω`
  reducible. The uniqueness is completed in §7.1 (printed p. 1082).
* Theorem 7.5, printed p. 1084: the segments of a multisegment can be enumerated
  so that `Δ_i` does not weakly precede `Δ_j` for `i < j` ("This is always
  possible"). The theorem's last statement gives a bijection between weak
  equivalence classes of irreducible representations and of multisegments. The
  last two items above concern the corresponding central characters: weakly
  equivalent multisegments have the same compatible characters, and two such
  characters differ by a determinant twist.
* Remark 4.4 (printed p. 1064) and Remark 4.8, equation (4.7) (printed p. 1065):
  compatibility is a condition on the small centre, and characters agreeing there
  differ by a twist.

[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
