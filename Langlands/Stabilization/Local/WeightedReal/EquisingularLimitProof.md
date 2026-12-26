# Proof of the equisingular case of the real perturbation formulas

The module `Langlands.Stabilization.Local.WeightedReal.EquisingularLimitProof`
proves `EquisingularLimitStatement` of the module `EquisingularLimit` as the
theorem `equisingularLimit`.

Throughout, `X : RealJData D R a` is the perturbation datum, `p` a point of
`M(ℝ)` with `Equisingular D (X.C p)`, `y_H = D.point (exp(H) p)` the perturbed
point of `G̃(ℝ)`, `ν` the quotient measure `((X.measures p).orbit dg dh).ν` on
`G_p \ G(ℝ)`, and `a` also denotes the member `selfLevi = ⟨a, _⟩` of
`leviSpaces R a` (membership by `self_mem_leviSpaces`).

The mathematical source is MW II.1.2 and II.1.5 (Moeglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1): when the centralizer
of `γ` in `G̃` has the same neutral component as its centralizer in `M̃`, no
root of the centralizer restricts to a nonzero form on `𝔞_M`, the rank-one
correction factors are all `1`, and the weighted orbital integral is the
direct integral `equisingularJ` (MW II.1.2: "dans le cas où `M_γ = G_γ`, on
retrouve celle donnée plus haut"). The Lean proof follows this route; the
analytic part is a dominated convergence argument.

## Part (A): the sums are the term of `a`

Assume `(X.correction p).realRoots = ∅`.

1. **Coefficients vanish.** `descendVector_empty`: descending a vector system
   over the empty set of real roots gives `0`, since `projectedRho` over `∅`
   is an empty sum and `coord.symm 0 = 0`. With `indivisibleRoots ∅ = ∅` this
   gives `original_eq_zero` and `modified_eq_zero`.
2. **Families are constant.** `correctionFamily_zero_coeff`: with zero coefficients
   every root factor is `exp(Λ(0) · …) = 1`, so the family is the constant
   `1`. Hence `arthurFamily_eq_one` and `mwFamily_eq_one`: for every height
   `H` both chamber products are the constant family `1`.
3. **Levi coefficients of the constant family.**
   `leviCorrection_const_one`: for a root set `R`, a Levi space `a` of `R`
   and `L ∈ leviSpaces R a`, the Levi coefficient `leviCorrection R a L 1`
   is `1` if `L = a` and `0` otherwise. Proof: write `L = leviSpaceOf R x`
   with `x ∈ a` (`mem_leviSpaces_iff_exists_point`); the roots vanishing on
   `L` are the Levi roots `leviRoots R (posSet R x)` of the face of `x`
   (`filter_restrictedRoot_leviSpaceOf`, `leviRoots_posSet_eq_filter`), a
   root set with `a` as Levi space and central space `L`. The constant
   family `1` is the height family of the zero heights, so by `weightHull`
   its value at `0` is the volume of the point `{0}` in the relative space
   `a ⊓ Lᗮ`. If `L = a` that space is `0` and the volume is `1`
   (`volume_real_singleton_of_subsingleton`, from the unit volume of the
   parallelepiped of an orthonormal basis); otherwise `L < a` and
   `a = L ⊔ (a ⊓ Lᗮ)` forces `a ⊓ Lᗮ ≠ 0`, where Lebesgue measure has no
   atoms (`volume_real_singleton_of_nontrivial`).
   `RealJData.leviCorrection_one` restates this on `leviSpaces R a`.
4. **The sums.** `perturbationSum_one`: a perturbation sum of a family that
   is `1` at every height is its term `perturbedJ H a`. So `mwSum_eq` and
   `arthurSum_eq` give `mwSum H = arthurSum H = perturbedJ H a` for all `H`.
5. **Height zero.** `quotientWeight_self`: the weight of `a` is defined from
   the initial heights `X.A`, so its descent to the quotient is
   `X.A.orbitWeight volume (X.C p)`. Since `exp 0 = 1`, `y_0 = D.point p`
   and `density_zero_self` identifies the density of `a` at `H = 0` with
   `equisingularDensity X.A volume (X.C p) w f`; `perturbedJ_zero_self`
   gives `perturbedJ 0 a = equisingularJ X.A volume (X.C p) he _ w f`.

## Part (B): convergence

Assume further that `ω` is continuous, the weights `X.quotientWeight p L` are
measurable, `D(y_H)^{1/2} → D(y_0)^{1/2}` along `regularApproach R a`, and
`PerturbedOrbitDomination X w p ν`. Fix a test `f`.

1. **Filter.** `regularApproach R a` is not trivial, since the heights off
   the finitely many nonzero restricted root walls are dense
   (`dense_inner_ne_zero`), and it is countably generated.
2. **Bound.** `f` is continuous with compact support, so `‖f‖ ≤ C` for some
   `C`; the domination hypothesis at the compact set `tsupport f` gives an
   integrable `F ≥ 0`. `norm_density_le`: if `|ω(x)| |v_L(x)| ≤ F(G_p x)`
   whenever `x⁻¹ y_H θ(x) ∈ tsupport f`, then
   `‖density H L q‖ ≤ C F(q)` for every coset `q`. (At `q = G_p x` the
   density is `ω(x) f(x⁻¹ y_H θ(x)) v_L(x)` when `ω` is trivial on `G_p`,
   computed by `weightedOrbit_mk`, and `0` otherwise; the value of `f`
   vanishes off its support.) So, eventually in `H`, all densities are
   bounded by `C F`.
3. **Measurability and continuity.** `continuous_weightedOrbit_rational`:
   for continuous `ω` and `f` the weighted orbit function is continuous on
   the quotient (it descends a continuous function through the quotient
   map); with the measurable weight the density is a.e. strongly measurable
   (`aestronglyMeasurable_density`). `continuous_point` and
   `continuous_conj_point`: `H ↦ y_H` and `H ↦ x⁻¹ y_H θ(x)` are continuous
   (by continuity of `exp` and of the Levi embedding on real points), so
   `continuous_density_apply` gives continuity of `H ↦ density H L q` at
   every coset `q` for each Levi index `L`. At `H = 0` the density retains
   the weight `v_L`. For `L = a`, `density_zero_self` identifies this value
   with the equisingular density at `q`.
4. **Integrability.** For `H` eventually, every density is integrable as it is
   measurable and bounded by `C F`. The equisingular density is measurable,
   and bounded by `C F` as the pointwise limit of functions bounded by `C F`
   along a nontrivial filter; hence it is integrable.
5. **Limits.** Dominated convergence along the countably generated filter
   (`tendsto_integral_filter_of_dominated_convergence`) gives
   `∫ density H a dν → ∫ equisingularDensity dν`; multiplying by the
   convergent discriminant factor, `perturbedJ H a → equisingularJ`. By
   part (A) this is the limit of `mwSum` and of `arthurSum`, and since the
   filter is nontrivial and `ℂ` is Hausdorff, `arthurJ` and `weightedJ`
   (the limits taken with `limUnder`) both equal `equisingularJ`.
