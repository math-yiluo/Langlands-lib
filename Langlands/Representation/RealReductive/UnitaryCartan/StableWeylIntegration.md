# The stable Weyl integration formula near a regular point

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegration`.

This module defines the characteristic polynomial coordinates and the Weyl Jacobian of the
group `G = productUnitaryGroup ι n p`, and states, without proving it, the Weyl integration
formula for functions of the characteristic polynomials supported near those of a regular
point.

## Setting

`G` is the unitary subgroup `{g | g σ_p(g) = 1}` of the units of `ι → M_n(ℂ)`, for the
signature adjoint `σ_p` (module `Langlands.Representation.RealReductive.UnitaryCartan`). Its
factor `i` is the unitary group of the hermitian form `diag(1^{r_i}, (-1)^{n - r_i})` with
`r_i = min(p_i, n)`, written `U(p_i, n - p_i)`. The module
`Langlands.Representation.RealReductive.UnitaryCartan.LieStructure` makes `G` a linear Lie group
with Lie algebra `𝔤 = unitaryLie ι n p = {X | σ_p(X) = -X}`
(`isExpLieAlgebra_unitaryLie ι n p`), for the normed algebra structure on `ι → M_n(ℂ)` that it
installs as local instances. For a point `δ`, `unitaryCentralizerLie ι n p δ` is the subspace
`𝔤_δ = {Y ∈ 𝔤 | Y δ = δ Y}`, the Lie algebra of the centralizer `pointCentralizer ι n p δ`.

## Definitions

- `charpolyCoeffs ι n p g : ι → Fin n → ℂ`. Its value at `(i, k)` is the coefficient of `X^k` in
  the characteristic polynomial of the factor `g_i`. The characteristic polynomials are monic of
  degree `n`, so `charpolyCoeffs ι n p g` determines them. Write `χ(g)` for it.
- `unitaryWeylJacobian ι n p δ u : ℝ`. If `1 - Ad(u⁻¹)` maps `𝔤_δ` into itself, it is the absolute
  value `|det(1 - Ad(u⁻¹))|` of the determinant of the real linear map induced by
  `1 - Ad(u⁻¹)` on `𝔤 / 𝔤_δ`, where `Ad` is the adjoint action of
  `isExpLieAlgebra_unitaryLie ι n p`, that is, `Ad(g) X = g X g⁻¹`. Otherwise it is `0`. For `u` in
  the centralizer of a regular point `δ`, `Ad(u⁻¹)` fixes `𝔤_δ` pointwise
  (`adjoint_eq_of_mem_pointCentralizer` of the module `LieStructure`), so the first case applies.
  This is the Jacobian of the conjugation map `(x, u) ↦ x⁻¹ u x` transverse to the centralizer,
  as in Harish-Chandra's Weyl integration formula (Wallach 1988, §2.4.4).

  For orientation (this module does not prove it): if `δ` is regular and `u` commutes with `δ`,
  choose in each factor an eigenbasis of `δ_i`, in which `u_i` is diagonal with entries
  `μ_{i,1}, …, μ_{i,n}`. The complexification of `𝔤 / 𝔤_δ` is the space of off-diagonal
  matrices, on which `Ad(u⁻¹)` multiplies the `(a, b)` entry by `μ_{i,b} / μ_{i,a}`. So the
  Jacobian is `∏_i ∏_{a ≠ b} |1 - μ_{i,b} / μ_{i,a}|`, which is `∏_i ∏_{a ≠ b} |μ_{i,a} - μ_{i,b}|`
  when all eigenvalues have absolute value one.

## Statement

`UnitaryStableWeylIntegrationStatement ι n p` says the following. Let `μG` be a Haar measure on
`G`, let `c > 0`, let `γ₀` be a regular point (`IsRegularPoint`: the characteristic polynomial of
every factor has distinct roots), and let `M₀ : OrbitMeasures ι n p μG γ₀ c`, whose component
`M₀.centralizer` is the Haar measure of trace density `c` on the centralizer `T` of `γ₀`. Then
there are

- a neighbourhood `N` of `χ(γ₀)` in `ι → Fin n → ℂ`, and
- an open set `U` of `T` that contains `γ₀` and consists of regular points,

such that for every continuous `φ : (ι → Fin n → ℂ) → ℂ` vanishing outside `N`, every test
function `f` on `G` (`IsTestFunction`), and every choice `S` of stable class measures
`StableClassMeasures ι n p μG u c` at the points `u ∈ U`,

```
∫_G f(g) φ(χ(g)) dμG(g) = ∫_U φ(χ(u)) · unitaryWeylJacobian ι n p γ₀ u · SO_u(f) dM₀.centralizer(u),
```

where `SO_u(f) = (S u hu).stableOrbitalIntegral f` is the sum of the orbital integrals over
representatives of the conjugacy classes of `G` in the stable class of `u`. Both sides are
Bochner integrals. The integrand on the right is written as a dependent `if` on `u ∈ U`, because
`S` is only given at points of `U`.

The order of the quantifiers matters: `N` and `U` depend only on `μG`, `c`, `γ₀` and `M₀`, and the
identity holds for all `φ`, `f` and `S`. With densities fixed by `c`, the orbit measures in `S` are
unique, so `SO_u(f)` does not depend on the choice of `S`.

## Mathematical origin

The statement is the Weyl integration formula of Harish-Chandra, summed over the Cartan
subgroups in one stable class and localized near one regular point. Stable orbital integrals
on the Cartan subgroups of a real group and their smooth extension are the subject of Shelstad
(1983, §2.9). The following outline of a proof is derived from standard facts.

1. Write the conjugacy classes of `G` in the stable class of `γ₀` as the classes of
   `δ_j = x_j γ₀ x_j⁻¹` with `x_j ∈ ∏_i GL_n(ℂ)`. Since `γ₀` is regular, `σ(x_j) x_j` commutes
   with the centralizer `T` of `γ₀`, so `u ↦ x_j u x_j⁻¹` maps `T` isomorphically onto the
   centralizer `T_j` of `δ_j`. The index `j` labels real classes of elements, not real classes of
   Cartan subgroups: two indices can give the same Cartan subgroup. In `U(1,1)` the elements
   `diag(1, -1)` and `diag(-1, 1)` are stably conjugate, not conjugate in `G` (their eigenlines for
   `1` have opposite Hermitian signs), and both have the diagonal Cartan subgroup as centralizer.
   Each index `j` gets its own slice `U_j = x_j U x_j⁻¹ ⊂ T_j` around `δ_j`; slices with the same
   Cartan subgroup are disjoint when `U` is small.
2. If `U` is small and `N` is small compared with `U`, every `g` with `χ(g) ∈ N` is conjugate in
   `G` to a point of exactly one slice `U_j`, and to exactly one point `t` of it. The point `t` is
   found by following the eigenvalues of `g` near those of `γ₀` (they are distinct, and the
   eigenvalues of an element of `G` are stable under `λ ↦ conj(λ)⁻¹`): `g` has the characteristic
   polynomial of some `u ∈ U`, hence is conjugate in `∏_i GL_n(ℂ)` to `u`, and then to a point of
   one slice in `G`. The point is unique because `χ` is injective on `U` and the slices belong to
   distinct conjugacy classes of `G`. So the maps `Φ_j : (T_j y, t) ↦ y⁻¹ t y` from
   `T_j\G × U_j` to `G` are injective, their images are pairwise disjoint, and the union of the
   images contains `χ⁻¹(N)`. (The union can be larger than `χ⁻¹(N)`, since `N` may be small
   compared with `U`; only the inclusion is used.)
3. Each `Φ_j` is a local diffeomorphism with Jacobian `|det(1 - Ad(t⁻¹))|` on `𝔤/𝔱_j`. Being
   injective, it maps the product of the quotient measure on `T_j\G` with
   `|det(1 - Ad(t⁻¹))| dt` onto `μG` restricted to its image, when the quotient measure is
   compatible with `μG` and the Haar measure `dt` of `T_j`. This is the local form of the Weyl
   integration formula (Wallach 1988, §2.4.4, where the transverse differential `Ad(t⁻¹) - 1`
   appears). Put `F(g) = φ(χ(g)) f(g)`. It vanishes outside `χ⁻¹(N)`, and `χ⁻¹(N)` lies in the
   disjoint union of the images of the `Φ_j`, so
   `∫_G F dμG = Σ_j ∫_{U_j} |det(1 - Ad(t⁻¹))| ∫_{T_j\G} F(y⁻¹ t y) dy dt`, and
   `F(y⁻¹ t y) = φ(χ(t)) f(y⁻¹ t y)`. No global count of Cartan subgroups enters, so the
   factors `|W(G, T)|⁻¹` of the global formula (Wallach 1988, §7.4.1) do not appear: each
   index `j`, that is each conjugacy class of `G` in the stable class, contributes exactly
   one term.
4. The map `u ↦ x_j u x_j⁻¹` from `U` to `U_j` preserves the trace form, hence maps the Haar
   measure of trace density `c` on `T` to the Haar measure of trace density `c` on `T_j`, and it
   preserves the Jacobian and `χ`. Transport each term of step 3 to `U` along this map. For
   `u ∈ U` with `χ(u) ∈ N`, the points `x_j u x_j⁻¹` are pairwise non-conjugate in `G` and every
   element stably conjugate to `u` is conjugate in `G` to one of them (by step 2 and the
   injectivity of `χ` on `U`), so they represent the conjugacy classes of `G` in the stable
   class of `u`; for the other `u ∈ U` the factor `φ(χ(u))` vanishes. This gives the right side
   above, with
   `unitaryWeylJacobian ι n p γ₀ u = |det(1 - Ad(u⁻¹))|` on `𝔤/𝔱` and one orbital
   integral for each conjugacy class of `G` in the stable class of `u`.

## References

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §2.4.4.
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*,
  Publ. Math. Univ. Paris VII 15 (1983), §2.9.
