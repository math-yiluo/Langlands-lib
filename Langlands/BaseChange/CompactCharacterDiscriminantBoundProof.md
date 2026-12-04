# Harish-Chandra's compact discriminant bound for `GL_n`, proof

The module `Langlands.BaseChange.CompactCharacterDiscriminantBoundProof` proves the
proposition `Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement.{u, uV}` of
`Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement` as the theorem
`Langlands.BaseChange.compactCharacterDiscriminantBound`. The statement is used unchanged, no
hypothesis is added, and the universes `u` of the field and `uV` of the representation carrier
are independent.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `n` a natural number, `ρ` an
irreducible admissible complex representation of `GL_n(F)` (with the Library's local-field
topology) on a carrier `V`, and `K ⊆ GL_n(F)` compact. Then there is a real `C` with

`‖c‖ |D(g)|^{1/2} ≤ C`

for every regular semisimple `g ∈ K` and every character value `c` of `ρ` at `g`
(`HasCharacterValue ρ hρ g c`). Here `D = weylDiscriminant` is the Weyl discriminant and
`|·|` the normalized absolute value `LocalField.residueNormalizedAbsoluteValue F`. The
statement's Markdown page compares these conventions with the source.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, literature ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15):

- Theorem 16.3, printed p. 75: `|D_G|^{1/2} Θ_π` is locally bounded on `G` for the character
  `Θ_π` of an irreducible admissible representation `π`; the statement takes `G = GL_n(F)`
  and keeps only this clause, as an estimate on compact sets;
- §21, printed pp. 84–86: the deduction of Theorem 16.3 by semisimple descent from the Lie
  algebra;
- Theorem 4.4, printed p. 31, clause (3), recorded as Corollary 6.2, printed p. 38: the local
  boundedness of `|η|^{1/2} T̂` on the Lie algebra.

## Proof

The theorem is the term

`compactCharacterBoundReduction.{u, uV} HarmonicAnalysis.lieAlgebraFourierBound.{u, u}`.

- `Langlands.BaseChange.compactCharacterBoundReduction` (module
  `Langlands.BaseChange.CompactCharacterBound.CompactBoundReduction`) proves
  `CompactCharacterBoundReductionStatement.{u, uV}`, the implication

  `LieAlgebraFourierBoundStatement.{u, u} → CompactCharacterDiscriminantBoundStatement.{u, uV}`.

  This is the descent of §21. Every conjugacy class of `GL_n(F)` has a semisimple element `s`
  in its closure. Near `s`, the character of `ρ` is descended to a conjugation-invariant slice
  distribution `T₀` on the centralizer algebra `S` of `s`, a finite-dimensional semisimple
  `F`-subalgebra of `M_n(F)`. The module
  `Langlands.BaseChange.CompactCharacterBound.PointwiseDescent` carries a character value `c`
  of `ρ` at a point `g` near `s` to the same local value of `T₀`: `T₀` equals `c` times the
  Haar measure of `S` near the corresponding point `y = exp Z - 1`.

  The Lie algebra bound is not applied to `T₀` itself. In exponential coordinates, `T₀`
  corresponds near `0` to a conjugation-invariant distribution `Dexp` on `S`. Howe's
  restriction (`characteristicHoweRestriction`) gives a separate conjugation-invariant
  distribution `Dsmall`, supported in the closure of the conjugation saturation of a compact
  set. It agrees with the Fourier transform of `Dexp` on the tests invariant under translation
  by a compact open subgroup `M`. The hypothesis, applied to `Dsmall`, gives a Fourier
  density `Θ` of `Dsmall` with `‖Θ‖ |η_S|^{1/2}` bounded on compact sets. By Fourier
  inversion, `Dexp` has a local density on the tests supported in the annihilator of `M`.
  This density is `Θ`, reflected (`X ↦ -X`) and rescaled by the positive inversion constant.
  Since `|η_S(-X)| = |η_S(X)|`, it obeys the weighted bound near `0`. Integrating this density
  against characteristic functions of small compact open sets bounds the local value:
  `‖c‖ |η_S(Z)|^{1/2}` is at most a constant for `Z` near `0` (`cyclicDescendedLocalBound`,
  module `Langlands.BaseChange.CompactCharacterBound.DescendedFourierBound`). This is
  Harish-Chandra's identification in §21 of the descended character near zero with the
  Fourier transform of an invariant distribution `τ` whose support is compact modulo
  conjugation.

  The Weyl discriminant of `g = u exp(Z) s u⁻¹` is bounded by a constant times
  `|η_S(Z)|` (`weylDiscriminantExpComparison`, module
  `Langlands.BaseChange.CompactCharacterBound.DiscriminantComparison`, with
  `weylDiscriminant_conj`). So `‖c‖ |D(g)|^{1/2}` is bounded near `s`. Conjugation then
  gives a bound on a neighbourhood of each point of `GL_n(F)`, and a finite subcover of `K`
  gives the constant. The reduction module's Markdown page describes each step.
- `Langlands.HarmonicAnalysis.lieAlgebraFourierBound` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundProof`) proves
  `LieAlgebraFourierBoundStatement.{u, v}` for all universes, clauses (1) and (3) of
  Theorem 4.4 for the Lie algebra `A` of the unit group of a finite-dimensional semisimple
  algebra over `F`: the Fourier transform of a conjugation-invariant distribution supported in
  the closure of the saturation of a compact set has a locally integrable density `Θ`, and
  `‖Θ‖ |η|^{1/2}` is bounded on compact sets. It is taken here with `v = u`, because the
  reduction applies it to centralizer subalgebras of `M_n(F)`, which lie in the universe of
  `F`.

The reduction does not use the hypothesis that `g` is regular semisimple: the bound holds at
every point of `K` where `ρ` has a character value. The compiled theorem depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.
