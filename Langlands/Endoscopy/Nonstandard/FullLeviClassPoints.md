# Class points at the full Levi subset

The module `Langlands.Endoscopy.Nonstandard.FullLeviClassPoints` (namespace
`Langlands.Endoscopy.Weighted.FullLevi`) shows that the class points of the
local Lie family at the full Levi subset meet each rational orbit of a regular
stable toral class exactly once. Write `Ω` for the separable closure of `F`.

## Conjugacy over extension fields

For rational Lie vectors of a group `G` over `F`, `LieConjugateOver K Y Y'`
means that some point of `G` over `K` carries `Y` to `Y'`.

- `lieKernelMapLinear_ofId`: extending a rational vector to `K₁` and then
  along an `F`-algebra map `K₁ → K₂` is extending it to `K₂`.
- `lieConjugateOver_map`: conjugacy over `K₁` gives conjugacy over `K₂` for any
  `F`-algebra map `K₁ → K₂` (by `adjoint_naturality`).
- `lieConjugateOver_symm`, `lieConjugateOver_trans`: conjugacy over a fixed
  field is symmetric and transitive.
- `lieConjugateOver_of_mem`: two rational vectors in one stable toral class
  `stableToralClass d X` are conjugate over the field of the pinning `d`
  (both are conjugate to the toral vector, `DiagramLieCoverTorus.mem_iff_vec`).
- `stableToralClass_eq`: let `F` have characteristic zero, `K` be an
  algebraic closure, `X` be regular and `Y₀` lie in `stableToralClass d X`.
  If `Ω'` is a field with `φ : Ω' ≃ₐ[F] K` and `y` is conjugate over `Ω'` to
  `Y₀`, then `stableToralClass d X` is the set of rational vectors conjugate
  over `Ω'` to `y`. The class consists of the vectors conjugate to `Y₀` over
  `K` (`stableToralClassRational`), and conjugacy over `K` and over `Ω'`
  agree through `φ`.

## Class points with the identity embedding

- `targetMapLinear_id`, `point_id`: with the identity embedding the class
  point of `x` at a class `c` is the endpoint of the chosen transporter.
- `representatives_point`: for a Galois extension `K` and class points `A` of
  a rational vector `x`, the class points `GeometricLie.point K G (𝟙 G) x A`
  represent the rational orbits of `{y | LieConjugateOver K x y}` exactly
  once. A conjugate `y = g • x` gives the transporter `g`, whose rational class
  has a chosen representative rationally conjugate to it
  (`rationalClass_eq_iff`); two class points in one rational orbit have the
  same rational class.

## Lifting stable classes to the separable closure

With `φ : Ω ≃ₐ[F] K`, a pinning `P` of `G` over `K` and its lift
`sepPin φ P` (`Langlands.Endoscopy.Weighted.SplittingFieldLift`):

- `mem_stableToralClass_sep_of_chart`: a rational vector carried over `Ω` onto
  the chart vector of the moved values `sepValues φ P U` lies in
  `stableToralClass (sepPin φ P) (sepToral φ P U)`, with witness
  `sepTangent φ P U` (`Langlands.Endoscopy.Weighted.SplittingFieldChart`).
- `mem_stableToralClass_sep_of_mem`: every point of `stableToralClass P U`
  lies in `stableToralClass (sepPin φ P) (sepToral φ P U)`
  (`mem_stableToralClass_sep`).

## The representatives of the family

For the local Levi datum `localLevi A … Q E hQ`
(`Langlands.Endoscopy.Nonstandard.FullLeviLocal`), a point `g` over `Ω` and
an isomorphism `t` of tori such that conjugation by `g` carries the torus of
the lifted pinning of `A` to that of `Q` composed with `t`, and `E` matching
the characters through `t`:

- `weight_trans_chartPullback`: the weights of `leviCoordinates Q E`, pulled
  back along `t`, are those of `sepDatum φ A.pin`.
- `y_mem_stableToralClass`: for a local Lie family `U` and a regular
  parameter `b` with `toralOrbit Set.univ (pointTransport φ X) = b.val`, the
  representative `U.y b` lies in
  `stableToralClass (sepPin φ A.pin) (sepToral φ A.pin X)`. The family gives
  `g₁` diagonalizing `U.y b` onto the chart vector of `Q` at the moved values
  (`LocalLieFamily.represents`, `LocalLevi.diagonalizes_iff`). The point `m`
  over `Ω` with section `g` satisfies `ConjugatesTori` for `t`, so by
  `ConjugatesTori.adjoint_chartVector` and `weight_trans_chartPullback`,
  `m⁻¹ g₁` carries `U.y b` onto the chart vector of the lifted pinning, and
  `mem_stableToralClass_sep_of_chart` applies.
- `representatives_family`: if moreover `F` has characteristic zero, `K` is
  an algebraic closure and `stableToralClass A.pin X` is nonempty, then the
  class points `GeometricLie.point Ω C.M C.i (U.y b) (U.orbit b).A` of the
  family represent the rational orbits in `stableToralClass A.pin X` exactly
  once. For `Y₀` in the class, `U.y b` and `Y₀` lie in one stable class over
  `Ω` (`y_mem_stableToralClass`, `mem_stableToralClass_sep_of_mem`), so they
  are conjugate over `Ω`; `X` is regular because the regular parameter `b`
  contains its moved values (`toralRegular_of_toralOrbit`); then
  `stableToralClass_eq` with `Ω' = Ω` and `representatives_point` conclude.
