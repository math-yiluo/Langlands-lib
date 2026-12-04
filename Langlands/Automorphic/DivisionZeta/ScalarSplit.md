# Positive scalars and the norm-one group

Throughout, `F` is a number field and `A` a finite-dimensional `F`-algebra,
with group scheme of units `G` in the scalar basis `Module.finBasis F A`,
adelic points `P`, and canonical norm-one subgroup `H`.

## The scalar ray

`divisionRay F A t` is the adelic point of `G` given by the central scalar
unit whose archimedean components all equal `exp t` and whose finite
components equal one. It is `divisionPositiveScalar F A (expUnit t)`.
`divisionRay_zero`, `divisionRay_add` and `divisionRay_neg` show that it is a
homomorphism from the additive real line, `continuous_divisionRay` that it is
continuous (scalar inclusion is continuous for the module topology on the
adelic algebra, transported by `FiniteAlgebraUnits.affinePointsContinuousEquiv`),
and `divisionRay_commute` that it is central.

## Reduced norm and determinant norm

For central simple `A`, `divisionRate F A = [F:ℚ] n`, where `n` is the reduced
degree; it is positive (`divisionRate_pos`) and
`divisionRate_mul_degree` gives `divisionRate F A * n = [F:ℚ] d` with
`d = dim_F A = n²`. `reducedNormAbs_ray` states that the reduced-norm absolute
value of `divisionRay F A t` is `exp (divisionRate F A * t)`; it combines
`reducedNorm_scalar` (the reduced norm of a scalar `a` is `a^n`) with
`PositiveRealIdeles.absoluteValue_full`.

When every nonzero element of `A` is a unit (hypothesis `hdiv`):

- `continuous_reducedNormAbs` writes the reduced-norm absolute value as
  `exp (log |det ρ(g⁻¹)| / n)`, where `ρ = adelicRightRegular F A` is the
  inverse-right-regular representation: `ρ(g)` is the matrix of right
  multiplication by `g⁻¹`. `absDet_adelicRightRegular` gives
  `|det ρ(g)| = |Nrd(g⁻¹)|^n`; applied at `g⁻¹` it gives
  `|det ρ(g⁻¹)| = |Nrd(g)|^n`. This is positive, so its real logarithm
  divided by `n` is `log |Nrd(g)|`, and the displayed formula holds. The
  right side is continuous in `g`, hence so is the reduced-norm absolute
  value.
- `reducedNormAbs_normOne` proves that every point of `H` has reduced-norm
  absolute value one: `mapNormOne` sends `H` into the norm-one subgroup of the
  general linear group, where the determinant has idelic absolute value one,
  and the `n`th root of a nonnegative real equal to one is one.
- `adelicTwist_mul_ray` shows that right multiplication of the second argument
  of `adelicTwist` by `divisionRay F A t` multiplies the row matrix on the left
  by the archimedean diagonal torus element with every entry `t` (in the
  logarithmic coordinates of `torInf`).
- `divisionThetaNorm_ray_bound`: for compact sets `K`, `L` of adelic points, a
  row-dominated test and any real `r > [F:ℚ] n²`, there is `C ≥ 0` such that
  the absolute theta sum at `x ∈ K` and `y · divisionRay F A t` with `y ∈ L` is at
  most `C exp (-r t)` for every real `t`. This applies `thetaNormRealBound` to
  the compact image of `K × L` under `adelicTwist`.
- `divisionTheta_ray_poisson`: for a Schwartz–Bruhat test `Φ` and norm-one
  points `x`, `y`,

  `θ_Φ(x, y a_t) + Φ(0) = exp (-[F:ℚ] n² t) (θ_{Φ̂}(y, x a_{-t}) + Φ̂(0))`,

  where `a_t = divisionRay F A t` and `θ` is `divisionTheta`. It follows from
  `divisionTheta_poisson`, the determinant formula `absDet_adelicTwist`, norm
  one of `x` and `y`, `reducedNormAbs_ray`, and centrality of `a_t`, which moves
  the inverse scalar from the left of the reflected argument to the right.

## The splitting

Assume further that `G` is connected reductive (hypothesis `hG`). By
`canonicalSubgroup_division_eq_positiveScalar` the canonical positive centre
is the image of `divisionPositiveScalar`, so it contains every `a_t`. The
private continuous isomorphism `divisionCentreEquiv` from `Multiplicative ℝ`
to the canonical positive centre sends `t` to `a_t`; its inverse is
`g ↦ log |Nrd g| / divisionRate F A`, which is a left inverse by
`reducedNormAbs_ray`, and surjectivity follows from the description of the
centre as the image of the positive scalars. `divisionSplit` composes it with
`positiveCentreEquiv` and `intrinsicNormOneDecomposition`, giving a continuous
group isomorphism `Multiplicative ℝ × H ≃ P` with
`divisionSplit_apply : (t, h) ↦ a_t · h`.

## Haar measures

On `Multiplicative ℝ` the measurable structure, Borel structure and second
countability are those of `ℝ` (scoped instances `divisionLogMeasurable`,
`divisionLogBorel`, `divisionLogSecondCountable`). `logVolume` is Lebesgue
measure on the logarithmic coordinate; it is a Haar measure
(`logVolume_isHaarMeasure`, from translation invariance of Lebesgue measure)
and σ-finite. `divisionProductHaar F A` is `logVolume` times the Haar measure
of `H`, and is a Haar measure on the product (`divisionProductHaar_isHaarMeasure`).

The pullback of the ambient Haar measure of `P` along `divisionSplit` is a
left Haar measure on the product. By uniqueness of Haar measure it is
`divisionHaarScalar F A hdiv hG • divisionProductHaar F A`, where
`divisionHaarScalar` is the Haar scalar factor between them and is positive
(`divisionHaarScalar_pos`). `measurePreserving_divisionSplit` records that
`divisionSplit` is measure preserving from this multiple of the product Haar
measure to the ambient Haar measure. The same constant appears in both Mellin
integrals of the functional equation.

`reducedNormAbs_divisionSplit_cpow` computes the zeta weight in these
coordinates: `|Nrd (a_t h)|^s = exp (divisionRate F A · s · t)` for `h ∈ H`.

## Instance path

The module locally removes the instance
`Module.FaithfullyFlat.instOfNontrivialOfFree`. Under `Nontrivial A` that
instance gives a second proof of `Module.Free F A`, and hence a second
elaboration of `FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`. The
two elaborations are definitionally equal, but the group scheme is
reducible, so unifying them unfolds its construction. The removal keeps
the instance path of the definitions this module uses. It does not
affect importing modules.

## Source

The scale decomposition of the idele-type group into the positive reals and a
norm-one group, and the determinant in the division-algebra Poisson argument,
are in A. Weil, *Basic Number Theory*, 2nd ed. (1973), Chapter XI §2, printed
pp. 203–206 (PDF pp. 220–223). The retained source is
`weil-1973-basic-number-theory`, SHA-256
`32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`. The
corresponding step of Godement–Jacquet, *Zeta Functions of Simple Algebras*,
LNM 260 (1972), is §13, printed pp. 176–179.
