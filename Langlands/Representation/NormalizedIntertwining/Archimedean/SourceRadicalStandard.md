# The source and target radical measures in standard coordinates

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SourceRadicalStandard`.

- `scalarRadicalPattern_apply_upper`, `_same`, `_lower`: the entries of a pattern point;
  `scalarRadicalPattern_of_forall_not`: an empty pattern gives the identity.
- `diagonalConj_scalarRadicalPattern` and `map_diagonalConj_scalarRadicalPattern`: conjugation by
  a diagonal matrix of signs multiplies each radical entry by a sign and preserves the product
  measure of an additive Haar measure invariant under negation;
  `map_diagonalConj_scalarRadicalPattern_of_eq` allows a shape equal to the given one.
- `map_scalarRadicalPattern_eq_conjugated`: for an additive Haar measure `μ` on `F`, a shape
  `A` and `g`, the product measure `μ^{dim}` on the radical entries carried by
  `x ↦ g u_A(x) g⁻¹` is the conjugated radical measure of the Library
  (`BlockShape.conjugatedRadicalMeasure`) with scale one, pushed into `GL_n(F)`;
  `map_radicalEntryMeasure_val` is the case `g = 1`, and `map_scalarRadicalPattern_eq_target`
  the case of the target radical `w⁻¹ U_{σB} w`.
- `reverseWeylProduct_val`: `t = w_{σ⁻¹} w_σ` is a diagonal matrix of signs.
- `map_scalarRadicalPattern_eq_source`: for an additive Haar measure `μ` on `F` invariant under
  negation, the product measure `μ^{dim}` on the radical entries of `B` carried by `u_B` is
  `WeylRadicalMeasures.sourceRadicalMeasure B σ μ 1`, pushed into `GL_n(F)`. The source
  radical measure is built on the twice permuted shape, which equals `B`
  (`permutedShape_reverse`), conjugated by the sign matrix `t`; conjugation by `t` preserves the
  product measure.
