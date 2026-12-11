# Coefficient charts of the Levi levels of elementary parameters

An `ElementaryLeviLevel` presents the two Levi levels of an elementary
parameter as fixed points of a Kottwitz level on a large group `A`. It also
supplies block-diagonal matrix charts of `A` over coefficient fields. This
module reads Kottwitz's norm relation between fixed points through those charts.
It deduces that corresponding elements `m₀ t` and `m₁ u` of the two elementary
sets have the same stable class, in the sense of the predicates
`SimilitudeModel.IsStablyConjugate` and `UnramifiedSimilitudeDatum.IsNormOf` of
`SimilitudeRegularCentralizers`.

The module first proves general matrix facts.

- `conj_eq_of_commute_regular`: let `a` have separable characteristic
  polynomial and let two conjugations carry `a` to the same matrix. Then they
  agree on every matrix commuting with `a`, because such a matrix is a
  polynomial in `a`.
- `commute_diagonal_of_mem_leviSubgroup`: a block-diagonal matrix commutes with
  a diagonal matrix that is constant on the blocks.
- `exists_conj_of_charpoly_eq` and `charpoly_conj`: in the ambient unit group of
  an unramified unitary datum, a regular semisimple element is conjugate to
  every element with the same characteristic polynomial in each factor.
  Conjugation preserves these polynomials.
- `charpoly_eq_of_baseChange`: equal component characteristic polynomials after
  base change give equal ones over the base factors. Every base factor lies
  under some factor of the scalar extension (`componentSource_surjective`), and
  scalar extension of coefficients is injective.

For an elementary Levi level `L`, `ambientChart w` reads the upper ambient
group in the coefficient field of the factor `w`. `levelChart w` is the
block-matrix chart of the large group in the same field. `leviAction` is the
cyclic generator restricted to the upper Levi. `exists_fixedL_norm` identifies
the ordered norm of an upper Levi element with Kottwitz's norm of its
fixed-point image. The chart of the base change of `t` is diagonal and constant
on the Levi blocks, so it commutes with the level charts
(`val_ambientChart_baseChange_t`, `commute_matrixChart_baseChange`).

Let `m₀` and `m₁` be Levi elements whose fixed-point images correspond through
a witness `c`. Then:

- `chart_norm_eq` and `chart_norm_mul_eq`: in each chart, the norm of `m₁`
  (respectively of `m₁ u`) is the conjugate by the chart of `c` of the base
  change of `m₀` (respectively of `m₀ t`).
- `multiplier_norm_mul_eq`: the scalar norm of the multiplier of `m₁ u` is the
  multiplier of `m₀ t`.
- `charpoly_norm_mul_eq`: the norm of `m₁ u` and the base change of `m₀ t`
  have equal component characteristic polynomials.
- `isNormOf_iff_isStablyConjugate`: for regular semisimple `γ`, `m₁ u` is a
  norm of `γ` exactly when `γ` is stably conjugate to `m₀ t`.

This is the identification of stable classes used in the proof of Proposition 3
of Labesse's paper.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 520–522.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. **60** (1986), §1, printed p. 241, the norm relation between fixed points.
`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
