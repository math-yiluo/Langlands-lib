# The quasi-split `SU_3`: rank-one charts of the apartment

Module `Langlands.Geometry.Building.SU3Regression.ApartmentCharts`, namespace
`Langlands.Geometry.Building`.

The apartment of the quasi-split `SU_3` is a line. Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Corollary 3.2.6 (printed pp. 152–153) describes its affine roots with a point
`x₀` as origin. If `E/F` is unramified, they are `±a + ℤ` and `±2a + ℤ`. If `E/F` is ramified,
they are `±a + ½ℤ` and `±2a + ½ + ℤ`. So the walls are the points where `t = ⟨a, x − x₀⟩` lies
in `½ℤ`, resp. `¼ℤ`. This module turns `2t`, resp. `4t`, into a rank-one chart in the sense of
`AffineRootSystem.RankOneChart` (module `Langlands.Geometry.Building.RankOneChart`). It deduces
that every chamber of the reduced building has exactly two vertices (§3.2(f), printed p. 156).
That is the first clause of `SU3ReducedBuildingStatement`. The module states no target
proposition.

## The form of a root

In namespace `ValuationBuildingData`, for valuation building data `B` over a nonarchimedean
local field (the translation space of the apartment is `TranslationSpace B.i`, the real
cocharacter space of `S` modulo the common kernel of the relative roots, and `rootForm B.i b`
is the linear form of a relative root `b` on it):

- `rootForm_eq_zsmul`: if `b = k • a` for a relative root `a` and `k ∈ ℤ`, then
  `rootForm b = k • rootForm a`. The four instances `b = a`, `-a`, `2a`, `-2a` are
  `rootForm_of_eq_self`, `rootForm_of_eq_neg`, `rootForm_of_eq_two_nsmul` and
  `rootForm_of_eq_neg_two_nsmul`.
- `rootForm_bijective_of_relativeRoots_eq`: if the relative roots are `{a, -a, 2a, -2a}`, the
  form of `a` is a bijection `TranslationSpace B.i → ℝ`. It is injective because a vector on
  which `a` vanishes is killed by all four roots (the Library's `eval_neg_char`,
  `eval_nsmul_char`), so it lies in the common kernel `rootAnnihilator`. It is surjective
  because the nonzero character `a` of the split torus `S` is nonzero on some real cocharacter
  (`exists_eval_ne_zero`).
- `affine_apply_eq`: an affine function `ψ` on the apartment satisfies
  `ψ z = ψ.linear (z -ᵥ x₀) + ψ x₀`.
- `affineOfForm f x₀ c` is the affine function `z ↦ f (z -ᵥ x₀) + c`, with derivative `f`
  (`affineOfForm_apply`, `affineOfForm_linear`). `affineOfForm_bijective`: for `s ≠ 0` and
  relative roots `{a, -a, 2a, -2a}`, `z ↦ s · rootForm a (z -ᵥ x₀)` is bijective.

## The two charts

Assume `relativeRoots B.i = {a, -a, 2a, -2a}`.

- `unramifiedSU3Chart hroots ha hx₀`, for an unramified base point `x₀`
  (`IsUnramifiedSU3BasePoint`: the affine roots are the `ψ` with derivative a relative root and
  `ψ(x₀) ∈ ℤ`). The coordinate is `2 · rootForm a (z -ᵥ x₀)` (`unramifiedSU3Chart_coord`). With
  `t = rootForm a (z -ᵥ x₀)`, an affine root `ψ` with `ψ(x₀) = n` is

  | derivative | `ψ z` | `s · (2t − m)` |
  | --- | --- | --- |
  | `a` | `t + n` | `½ · (2t + 2n)` |
  | `-a` | `-t + n` | `-½ · (2t − 2n)` |
  | `2a` | `2t + n` | `1 · (2t + n)` |
  | `-2a` | `-2t + n` | `-1 · (2t − n)` |

  and every integer `m` is the zero of the affine root `2t − m` (derivative `2a`, value `-m` at
  `x₀`).
- `ramifiedSU3Chart hroots ha hx₀`, for a ramified base point `x₀` for `a`
  (`IsRamifiedSU3BasePoint B a x₀`: derivative `±a` with `ψ(x₀) ∈ ½ℤ`, or derivative `±2a`
  with `ψ(x₀) ∈ ½ + ℤ`). The coordinate is `4 · rootForm a (z -ᵥ x₀)`
  (`ramifiedSU3Chart_coord`). An affine root with `ψ(x₀) = n/2` and derivative `±a` is
  `±¼ · (4t ± 2n)`. One with `ψ(x₀) = n + ½` and derivative `±2a` is `±½ · (4t ± (2n + 1))`.
  An even integer `m = 2k` is the zero of `t − k/2` (derivative `a`, value `(−k)/2` at `x₀`).
  An odd integer `m = 2k + 1` is the zero of `2t − k − ½` (derivative `2a`, value
  `(−k − 1) + ½` at `x₀`).

## Building data of `SU_3`

For a separable quadratic extension `E/F` of a nonarchimedean local field, a diagonal Hermitian
form `H` with weight `w`, and a KP building datum `D` of
`HermitianRoot.SchemeModel.groupScheme F E H w hw` satisfying `D.SatisfiesGroupAxioms`:

- `isRamifiedLocalQuadratic_of_not_isUnramifiedLocalQuadratic`: if `E/F` is not unramified
  (`IsUnramifiedLocalQuadratic`: every norm has even valuation), it is ramified
  (`IsRamifiedLocalQuadratic`: some norm has odd valuation).
- `su3_nonempty_rankOneChart`: `D.base.affineRoots` carries a rank-one chart. In the
  unramified case the relative roots `{a, -a, 2a, -2a}` come from `su3RelativeRoots` and the
  base point from `su3AffineRoots`. In the ramified case `su3AffineRoots` supplies both.
- `su3_ncard_vertices_of_isChamber`: for every building facet `C` with `D.base.IsChamber C.val`,
  the set of vertices `y` of the reduced building with `y ∈ D.base.buildingFacetClosure C` has
  exactly two elements. This is `ValuationBuildingData.RankOneChart.ncard_vertices_of_isChamber`
  applied to the chart above, with the apartment axioms taken from
  `hD.affineRootSystem.apartmentAxioms`.
