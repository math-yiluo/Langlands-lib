# The norm criterion in split coordinates

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F` whose base coefficient algebra is split, with split coordinates `P`
(`SimilitudeModel.SplitCoefficients`). Then the base similitude group is `GL_n(F) × Fˣ`
(`P.groupEquiv`) and the upper one is `GL_n(L) × Lˣ` (`D.upperSplitCoefficients P`). This module
shows that the elliptic norm criterion of Labesse, Astérisque 257 (1999), Proposition 2.5.3,
p. 61, reduces in this case to the general linear criterion of Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, Lemma 1.4, which
the Library proves as `ellipticNormCriterion`.

- `SimilitudeModel.SplitCoefficients.fst_determinant`: the first split coordinate of the
  determinant of a similitude is the determinant of its general linear component. The first
  coordinate of `P` is a ring homomorphism, so it commutes with the determinant
  (`RingHom.map_det`).
- `orderedNorm_generatorUnits`: the cyclic norm `∏_{i<d} σ^i(s)` on the units of `L` is the
  embedded field norm (`IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`).
- `det_mem_range_norm_of_isCocentreNorm`: if the cocentre image of `γ` is a norm, the
  determinant of the general linear component of `γ` is a norm from `L`. The first split
  coordinate of the cocentre equation gives
  `algebraMap(det γ₁) = algebraMap(N_{L/F}(z))` for the first coordinate `z` of the upper
  cocentre point, by `upperSplitCoefficients_extend` and `upperSplitCoefficients_action`.
  Injectivity of `algebraMap F L` concludes.
- `exists_isNormOf_of_isCocentreNorm_split`: if moreover the general linear component of `γ` is
  regular elliptic, `γ` is a norm. `ellipticNormCriterion` gives `δ₁ ∈ GL_n(L)` whose cyclic
  norm is associated with that component, and the upper similitude with components `δ₁` and
  the multiplier coordinate of the upper cocentre point is a norm-preimage of `γ` by
  `isNormOf_iff_split`.
