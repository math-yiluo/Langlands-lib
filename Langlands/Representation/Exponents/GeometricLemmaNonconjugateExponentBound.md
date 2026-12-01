# Strict exponent bounds for induced square-integrable representations along nonconjugate Levis

Lean module: `Langlands.Representation.Exponents.GeometricLemmaNonconjugateExponentBound`.

Let `G` be a group scheme over a nonarchimedean local field `k`, and let `P = M N` and
`Q = L U` be represented parabolics of `G` (closed subgroups with rational Levi
subgroups and geometric unipotent radicals). Suppose that `Q` is the dynamic parabolic of
a cocharacter `λ` of `G`, so that `L = Z_G(λ)` and `U = U_G(λ)`, and that `λ` factors as
`mu` through a split component `A` of `L`. Suppose also that the relative rank of `L` is
at most that of `M`, and that no element of `G(k)` conjugates `M(k)` onto `L(k)`. The main
theorem of this module is the following. Let `σ` be a smooth representation of `M(k)`
that is square integrable modulo the centre. Then every exponent of `A(k)` on
`r_Q i_P σ` (normalized induction followed by the normalized Jacquet functor) is strictly
smaller than one at `mu(t)`, for every unit `t` whose powers tend to `0`.

This is the core of the vanishing at the end of Waldspurger's proof of VI.4.1(i). The
module's sources are listed under "Mathematical origin" below.

## Declarations

### Group schemes (namespace `Langlands.GroupScheme`)

- `relativeRootRank_comp_iso_eq`: the relative rank of a torus `i : T → G` equals that of
  `i ≫ e.hom` for an isomorphism `e : G ≅ G'`.
- `isIso_of_isClosedSubgroup_of_range_eq_top`: a closed subgroup `p : P → G` with full
  functorial range is an isomorphism.
- `isIso_levi_comp_parabolic_of_relativeRootRank_le`: let `Q' = L' U'` be a rational
  parabolic of a connected reductive group `L`, and let `t : T → L'` be a torus whose image
  in `L` is a maximal split torus of `L`. If the relative rank of `L` at `t` is at most the
  relative rank of `L'` at `t`, then `L' ⟶ Q' ⟶ L` is an isomorphism. The proof writes
  `Q'` and `L'` as the dynamic parabolic and centralizer of a cocharacter through `t`
  (`exists_cocharacter_parabolic_levi`). If `Q'` were proper, `semistandardProperLeviRank`
  would make the rank of `L'` strictly smaller.
- Private helpers, used only in this module: `range_eq_top_of_iso` (an isomorphism has full
  range), and `range_comp_iso_eq_centralizer` and `range_comp_iso_eq_unipotent`. For an
  arbitrary `j` and an isomorphism `e : G ≅ G'`, these two carry the dynamic centralizer
  and the dynamic contracting subgroup of `λ` to those of `λ ≫ e`. They are private
  because the public `Langlands.GroupScheme.range_comp_iso_eq_centralizer` (module
  `Langlands.GroupScheme.Rational.TripleParabolicDescent`) is a different statement, for a
  monomorphism and an automorphism.

### Pieces of the geometric lemma (namespace `Langlands.Aubert.General.RepresentedParabolic.GeometricLemmaIntersectionDatum`)

A `GeometricLemmaIntersectionDatum D` for a point `z` of `G(k)` consists of a parabolic
`P' = M' N'` of `M`, a parabolic `Q' = L' U'` of `L` and an isomorphism `φ : L' ≅ M'`
compatible with conjugation by `z`. The module
`Langlands.Representation.Geometric.RepresentedGeometricLemmaStatement` defines it and its
piece functor `D.pieceFunctor = i^L_{Q'} ∘ ι ∘ r^M_{P'}`.

- `range_levi_eq_centralizer`, `range_radical_eq_unipotent`: suppose `L = Z_G(λ)`,
  `U = U_G(λ)`, and `ξ` is a cocharacter of `M` whose image in `G` is `zλz⁻¹`. Then
  `M' = Z_M(ξ)` and `N' = U_M(ξ)`.
- Private helpers, used only in this module: `range_isIso_comp` (`range (f ≫ j) = range j`
  when `f` is an isomorphism) and `pointImage_comp_innerIso` (the rational points of
  `j ≫ Int(g)` are the conjugate by `g` of the rational points of `j`).
- `exists_conj_eq_of_isIso_levi`: suppose `M' ⟶ M` is an isomorphism and the relative rank
  of `L` is at most that of `M`, both measured at maximal split tori. Then conjugation by
  `z⁻¹` carries `M(k)` onto `L(k)`. The ranks of `M` and `L` are compared at the torus of
  `D`. By `isIso_levi_comp_parabolic_of_relativeRootRank_le` the Levi `L'` is all of `L`,
  and `φ` identifies `L` with `M` up to conjugation by `z`.
- `norm_cocharacterPoints_lt_one_of_piece` (**strict bound on one piece**): under the
  hypotheses above, with the nonconjugacy hypothesis stated only for `z⁻¹`, let `σ` be
  square integrable modulo the centre of `M(k)` and let `χ` be a generalized
  eigencharacter of `A(k)` on `D.pieceFunctor.obj σ`. Then `‖χ(mu(t))‖ < 1` whenever
  `t^n → 0`.

### Glued functor (namespace `Langlands.Aubert.General.RepresentedParabolic`)

- `norm_cocharacterPoints_lt_one_of_isGluedFrom` (**main theorem**): suppose
  `leviJacquetInductionFunctor` (the functor `r_Q ∘ i_P` on representations of `M(k)`) is
  glued from the pieces of a finite family of intersection data `D i` (`IsGluedFrom`). Under
  the rank and nonconjugacy hypotheses above, the conclusion of the piece theorem holds for
  every generalized eigencharacter of `A(k)` on `r_Q i_P σ`.

## Proof of the piece bound

Let `χ` be an exponent of `A(k)` on the piece of `D`.

1. `exists_isSplitComponent_factor` gives a split component `a' : A' → L'` and a map
   `f : A → A'` relating `a` and `a'`. `exists_isNormalizedJacquetExponent_of_piece` then
   gives a normalized Jacquet exponent `ψ` of `σ` along `P'`, for the split component
   `a' ≫ φ` of `M'`, with `χ = ψ ∘ f` on points. The admissibility of `r^M_{P'} σ`, which that lemma needs, is
   `arbitraryParabolicJacquetAdmissibility`.
2. Through the maximal split torus of `D`, `mu` gives a cocharacter `ξ` of `M` whose image
   in `G` is `zλz⁻¹`. Then `M' = Z_M(ξ)` and `N' = U_M(ξ)`.
3. Suppose `ξ` pairs to zero with every relative root of `M`. Then `ξ` is central in `M`
   (`rootAnnihilatorCentrality`), so `M' = M`. By `exists_conj_eq_of_isIso_levi`,
   `z⁻¹ M(k) z = L(k)`, which contradicts the nonconjugacy hypothesis.
4. Otherwise some relative root `α` of `M` pairs positively with `ξ`. If the pairing is
   negative, replace `α` by `-α`, which is again a relative root (`relativeRootNegation`).
   The root subgroup of `α` has a nontrivial rational point `x`
   (`RelativeRoot.exists_rootPoint_actual`), and `x` lies in `U_M(ξ) = N'`
   (`RelativeRoot.subgroup_le_dynamicUnipotent`). The necessity half of Casselman's
   criterion, `norm_lt_one_of_squareIntegrable_dynamic_of_eq` (module
   `CasselmanNecessity`), applies to the square-integrable `σ`, the exponent `ψ`, and the
   point `ξ(t)` of the split centre of `M'(k)`. It gives `‖ψ(ξ(t))‖ < 1`, and this number is
   `‖χ(mu(t))‖`.

The glued theorem follows from the piece bound. A generalized eigencharacter of a glued
functor is one of some piece (`IsGluedFrom.exists_isGeneralizedEigencharacter`), and the
nonconjugacy hypothesis for every `g` covers the point `(z i)⁻¹` of that piece.

## Mathematical origin

The argument is the one that closes the proof of Waldspurger VI.4.1(i) (printed p. 309).
It is written out in the Markdown of
`Langlands.HarishChandraSchwartz.RationalSemistandard.InducedJacquetExponentGapStatement`
(module `RationalSemistandardInducedJacquetExponentGap`).

- **Filtration.** The geometric lemma of Bernstein and Zelevinsky (Lemma 2.12, printed
  p. 448) filters `r_Q i_P σ` by pieces indexed by double cosets. The represented form used
  here is `representedGeometricLemma`.
- **Pieces with `M ⊂ w⁻¹ Q w`.** These are excluded by the rank and nonconjugacy
  hypotheses, as in step 3.
- **The other pieces.** These are bounded by Casselman's criterion for square-integrable
  representations (Waldspurger III.1.1, printed p. 263), as in step 4.

In the Lean proof the two kinds of piece are told apart by whether the cocharacter `ξ`
over `zλz⁻¹` is central in `M`.

[Waldspurger (2003), III.1.1 and VI.4.1(i), printed pp. 263 and 306–309](https://doi.org/10.1017/S1474748003000082)

[Bernstein and Zelevinsky (1977), Lemma 2.12 and §6.4, printed pp. 448 and 468–469](https://doi.org/10.24033/asens.1333)
