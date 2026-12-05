# Restriction of fixed-level automorphic forms to an arbitrary real slice

The module `Langlands.Shimura.PEL.HarrisTaylorCMSliceRestriction` restricts automorphic forms
of the Harris similitude group to the norm-one group along an arbitrary pair `(t, g)` of a real
frame `t ∈ G(ℝ)` and a finite-adelic point `g ∈ G(𝔸_f)`. The restricted function is smooth on
the left quotient of the norm-one group `G¹ = HarrisUnitaryGroup n I d` by the component lattice
`Δ = cmHarrisComponentLattice D C U t g`. The restriction is compatible with the compact
and Lie actions. The Library's `cmHarrisAutomorphicSmoothRestriction` performs the same
restriction at the representatives `(t_a, g_a)` of a compact component atlas
`S : CMHarrisCompactComponents D C U`. This module allows every pair `(t, g)`.

Notation. `χ : positiveRealScalars →* ℂˣ` is a character of the positive real scalars. `U` is
a small level with finite-adelic subgroup `K_f`. `Forms` is the space of automorphic forms of
central character `χ` (for the stabilizer `D.positiveRealScalarStabilizer C`) fixed by `K_f`.
`j : G¹ → G(ℝ)` is the unitary inclusion of the archimedean involution.
`cmHarrisRealPoint D C` sends the matrix chart of `G(ℝ)` to the real points of the rational
group. `cmHarrisAutomorphicComponentFunction D C χ t g f` is the Library's function
`x ↦ f(cmHarrisRealPoint (t · j x), g)` on `G¹`.

## Uniqueness of the complexified Lie action

- `harrisUnitarySmoothDifferential_eq_lieAction`: for every subgroup `Δ` of `G¹`, the two
  complexified Lie actions on the smooth quotient `harrisUnitarySmoothQuotient n I d Δ` agree.
  These are `harrisUnitarySmoothDifferential Δ` and `harrisUnitarySmoothLieAction Δ`. Both
  differentiate right translation along the exponential curves `s ↦ exp(s Y)` of the real Lie
  model (`isHarrisUnitarySmoothQuotientDifferential` and
  `isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction`). Derivatives are
  unique, so the actions agree on the real Lie model. The real Lie model spans the complexified
  Lie algebra over `ℂ` (`harrisUnitaryLieModel_span`).

## The slice function

- `cmHarrisFixedForm_finite_mul`: a form fixed by `K_f` satisfies `f(x, g k) = f(x, g)` for
  `k ∈ K_f`.
- `cmHarrisForm_rational_mul`: an automorphic form is left invariant under the diagonal image of
  the rational similitudes.
- `cmHarrisSliceFunction_invariant`: for a `K_f`-fixed form `f`, the slice function
  `x ↦ f(t · j x, g)` is left invariant under `Δ`. An element of `Δ` has the form
  `t⁻¹ γ t` (`cmHarrisRealComponentMap_inclusion`), where `γ` is rational of multiplier one and
  `g⁻¹ γ g ∈ K_f`. Left invariance under `γ` and right invariance under `g⁻¹ γ g ∈ K_f` give the
  claim.
- `contDiffAt_cmHarrisSliceFunction`: for every automorphic form `f` of character `χ` and every
  `x ∈ G¹`, the function `Y ↦ f(t · j(exp(Y) x), g)` on the real Lie model is smooth at `0`. The
  real coordinates of `t · j(exp(Y) x)` depend smoothly on `Y`. The form is smooth in these
  coordinates near the base point (`smoothFunctions_isSmoothIn`).

## The slice restriction

- `cmHarrisSliceRestriction D C χ t g : Forms →ₗ[ℂ] harrisUnitarySmoothQuotient n I d Δ` sends a
  `K_f`-fixed form to its slice function, descended to `Δ \ G¹`.
- `cmHarrisSliceRestriction_apply`: its value at the class of `x` is
  `f(cmHarrisRealPoint (t · j x), g)`.
- `cmHarrisSliceRestriction_eq`: at the representatives `(S.archimedean i, S.finiteAdelic i)`
  of a compact component atlas `S`, the slice restriction is
  `cmHarrisAutomorphicSmoothRestriction D C χ S f i`. The two agree by definition.
- `cmHarrisSliceRestriction_compact`: for `k` in the norm-one compact subgroup, the restriction
  of the archimedean translate of `f` by the image of `k` in the archimedean centralizer is the
  right translate by `k` (`harrisUnitarySmoothCompactAction`) of the restriction of `f`.
- `cmHarrisSliceRestriction_lie`: for `X` in the complexified norm-one Lie algebra, the
  restriction of `π(X) f` is `harrisUnitarySmoothLieAction Δ X` applied to the restriction of
  `f`. Here `π` is the Lie action on `K_f`-fixed forms and `X` enters it through the norm-one
  Lie inclusion followed by the inverse of the complex Lie chart. For `X` real, the action on
  forms is the right derivative along `D.pointsExp C`. Under the chart, `D.pointsExp C` is the
  norm-one exponential (`cmHarris_pointsExp_normOne`). So the restriction of `π(X) f` is the
  real derivative `harrisUnitarySmoothDifferential_real`. Every complex element is `Y − i Z` with
  `Y, Z` real (`exists_harrisUnitaryRealDirections`). The general case then follows by linearity
  and `harrisUnitarySmoothDifferential_eq_lieAction`.

## Provenance

Restricting automorphic forms on the adelic similitude group to the archimedean norm-one group
along a point of `G(𝔸_f)` is the standard passage from adelic automorphic forms to functions on
`Γ \ G(ℝ)`. Borel and Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos.
Pure Math. 33, part 1 (1979), §4.3 (printed p. 195) describe it for a reductive group: for a
form right invariant under `L` and `c ∈ G(𝔸_f)`, `f_c(x) = f(c x)` on `G_∞` is left invariant
under the arithmetic subgroup `Γ_c = G(F) ∩ c L c⁻¹`. Here the arithmetic subgroup is
restricted to multiplier one and conjugated by the real frame `t`, as in
`cmHarrisComponentLattice`.
