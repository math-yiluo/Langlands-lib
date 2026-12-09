# Functions with continuous one-parameter derivatives on a linear real reductive group

Module `Langlands.Representation.RealReductive.OrbitDirectionalSmooth`, namespace
`Langlands.RealReductive.RealReductiveGroup`.

## Setting

Let `R : RealReductiveGroup 𝔸 G`, with Lie algebra `𝔤 = R.lieAlgebra`, exponential map
`R.exp` and exponential charts `R.expChartedSpace`, whose chart at `g` has inverse
`Y ↦ g exp Y` (`expChart_symm_apply`). The module studies a family `F : ι → G → ℂ` of
continuous functions with a map `step : 𝔤 → ι → ι` such that, for every index `i`,
every `X ∈ 𝔤` and every `y ∈ G`,

`s ↦ F i (y exp (s X))` has derivative `F (step X i) y` at `s = 0`.

Only derivatives at `s = 0` along one-parameter subgroups are assumed; nothing is assumed
about linearity in `X` or about derivatives in other directions. The matrix coefficients of
the smooth vectors of a Fréchet representation, indexed by words in `𝔤`, form such a family
(`Langlands.Representation.RealReductive.SmoothVectorsLie`).

## Results

For such a family, with `hc : ∀ i, Continuous (F i)` and `hd` the derivative hypothesis:

- `hasFDerivAt_expDerivative`: `Z ↦ F i (x exp Z)` is (Fréchet) differentiable at `0` with
  derivative `expDerivative F step i x`, and `expDerivative_apply`: this derivative takes the
  value `F (step X i) x` at `X`. Hence `X ↦ F (step X i) x` is real linear (`step_add`,
  `step_smul`). The definition `expDerivative` writes the derivative in the coordinates of
  the basis `Module.finBasis ℝ 𝔤`.
- `hasFDerivAt_mul_exp`: at every point `Z₀`, `Z ↦ F i (g exp Z)` has derivative
  `expDerivative F step i (g exp Z₀)` composed with the derivative at `Z₀` of
  `expTransition Z₀`.
- `contDiffAt_mul_exp`: `Z ↦ F i (g exp Z)` is `C^∞` at `0`.
- `contMDiff_of_hasDerivAt_exp`: every `F i` is smooth (`ContMDiff` of order `∞`) for the
  exponential charts, and `groupDirectionalValue_eq_of_hasDerivAt_exp`: the invariant
  derivative `Langlands.Geometry.Manifold.groupDirectionalValue` of `F i` along
  `R.expChartLieEquiv X` is `F (step X i)`.
- Chart facts used on the way: `expChart_self`, `extChartAt_self`, `extChartAt_symm_apply`,
  and `contMDiffAt_iff_contDiffAt_mul_exp` (smoothness at `g` is smoothness at `0` of
  `Y ↦ f (g exp Y)`).

## Proof

**One-parameter subgroups.** `exp_add_smul` gives `exp ((s + t) X) = exp (s X) exp (t X)`,
so the hypothesis at `s = 0` for every base point gives the derivative of
`s ↦ F i (y exp (s X))` at every `s` (`hasDerivAt_mul_exp_smul`).

**Coordinates of the second kind.** For `X : Fin d → 𝔤`, `prodExpG X t` is the ordered
product `∏ᵢ exp (tᵢ Xᵢ)`. `exists_nhds_norm_sub_prodExpG_le` proves, by induction on `d`, that
for continuous derivatives `f' i` along the `Xᵢ` and every `ε > 0` there are a neighbourhood
`U` of `x` and `δ > 0` with

`‖f (y ∏ exp (tᵢ Xᵢ)) - f y - ∑ tᵢ f' i x‖ ≤ ε ∑ |tᵢ|` for `y ∈ U` and all `|tᵢ| < δ`.

The product splits off its first factor (`prodExpG_succ`). The first increment
`f (y exp (t₀ X₀)) - f y - t₀ f' 0 x` is bounded by `ε |t₀|` by the mean value inequality
(`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) for `s ↦ f (y exp (s X₀)) - s f' 0 x`,
whose derivative `f' 0 (y exp (s X₀)) - f' 0 x` is small for `y` near `x` and `s` small by
continuity. The remaining increment is the induction hypothesis at the moved base point
`y exp (t₀ X₀)`, which is why the estimate is uniform in `y`. At `y = x` this is
`hasFDerivAt_mul_prodExpG`: `t ↦ f (x ∏ exp (tᵢ Xᵢ))` has derivative `t ↦ ∑ tᵢ f' i x` at `0`.

**Exponential coordinates.** `exists_hasFDerivAt_mul_exp` takes the basis
`b = Module.finBasis ℝ 𝔤` and the inverse function theorem for the coordinates of the second
kind of the image of `G` in `𝔸ˣ`
(`Langlands.LinearLieGroup.IsExpLieAlgebra.exists_prodExp_coord` and `prodExp_coord_eq`):
there is a map `ψ`, smooth near `0` with `ψ 0 = 0`, such that `exp Z = ∏ exp (ψ(c Z)ᵢ bᵢ)`
for `Z` near `0`, where `c Z` are the coordinates of `Z` in `b`. The chain rule gives a
derivative of `Z ↦ F i (x exp Z)` at `0`. Composing it with `s ↦ s X` gives the derivative of
`s ↦ F i (x exp (s X))` at `0`, so its value at `X` is `F (step X i) x`
(`apply_eq_of_hasFDerivAt`); both are linear maps, so it equals `expDerivative F step i x`.

**Other points.** `expTransition Z₀ Z` is the projection to `𝔤` of `log (exp (-Z₀) exp Z)`,
with the local logarithm of `Langlands.LinearLieGroup.expPartialHomeomorph`. Where
`exp (-Z₀) exp Z` lies in the neighbourhood `nhdOne` of `1`, the logarithm lies in `𝔤` and
`exp Z = exp Z₀ exp (expTransition Z₀ Z)` (`exp_eq_mul_exp_expTransition`); this holds for `Z`
near `Z₀`, and `expTransition Z₀ Z₀ = 0`. Hence near `Z₀`,
`F i (g exp Z) = F i ((g exp Z₀) exp (expTransition Z₀ Z))`, and the chain rule gives
`hasFDerivAt_mul_exp`.

**Smoothness.** `contDiffAt_mul_exp_nat` proves `C^n` at `0` for all `i` and `g` by
induction on `n`. The case `n = 0` is continuity. For `n + 1`, by
`contDiffAt_succ_iff_hasFDerivAt` it suffices that the derivative
`Z₀ ↦ expDerivative F step i (g exp Z₀) ∘ D(expTransition Z₀)(Z₀)` is `C^n` at `0`. The
second factor is smooth: `(Z₀, Z) ↦ expTransition Z₀ Z` is smooth at `(0, 0)`
(`contDiffAt_uncurry_expTransition`), so `ContDiffAt.fderiv` applies
(`contDiffAt_fderiv_expTransition`). The first factor is a sum over `j` of the fixed
coordinate forms times `F (step bⱼ i) (g exp Z₀)`, which is `C^n` at `0` by the induction
hypothesis for the index `step bⱼ i`. Then `contDiffAt_infty` gives `C^∞`.

**Manifold statements.** `contMDiffAt_iff_contDiffAt_mul_exp` reads smoothness in the chart
at `g`, which sends `g` to `0` and has inverse `Y ↦ g exp Y`. For
`groupDirectionalValue_eq_of_hasDerivAt_exp`, the map `y ↦ F i (g y)` has manifold derivative
`expDerivative F step i g` at `1`, because in the chart at `1` it is `Z ↦ F i (g exp Z)`; the
invariant derivative evaluates this derivative at `X`.

## Provenance

The module supplies the analytic input of Knapp 1986, Proposition 3.9 for the Library's
definition of smooth vectors by iterated one-parameter derivatives
(`Langlands.RealReductive.smoothVectorsFrechet`): Knapp (§III.3, printed pp. 51–52, and
Borel–Wallach 2000, 0.2.3, printed p. 3) define smooth vectors by `C^∞` orbit maps, and the
results here show that the weaker condition implies it for the scalar matrix coefficients.
The proof is the one described above (telescoping in coordinates of the second kind, the
inverse function theorem and the transition between exponential charts); it does not follow
a specific published proof.

- A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton, 1986, §III.3,
  printed pp. 51–54. `knapp-1986-representation-theory-semisimple-groups`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., AMS, 2000, 0.2.3, printed p. 3.
  `borel-wallach-2000-continuous-cohomology-2nd-ed`.
