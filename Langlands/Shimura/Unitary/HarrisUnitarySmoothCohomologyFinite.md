# Finite-dimensionality of the smooth relative cohomology of the norm-one group

This file proves `HarrisUnitarySmoothCohomologyFiniteStatement n I d` (module
`Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs`) for all `n`, `I`, `d`, as the
theorem `harrisUnitarySmoothCohomologyFinite`. The statement says the following. Let `Δ` be
a discrete subgroup of the norm-one group `G¹ = HarrisUnitaryGroup n I d` (`1 < n`) with
compact left quotient. Let `π` be a Lie action on the smooth functions `S∞` of `Δ \ G¹` that
differentiates right translation, and let `(ρ, ξ)` be a finite-dimensional representation of
`G¹` with its differential. Then every relative cohomology space `H^q(𝔤, K; S∞ ⊗ W)`
(`(harrisUnitaryStabilizerPair n I d).tensorCohomology … π (ρ.comp (harrisUnitaryCompact n I
d).subtype) ξ q`) is finite-dimensional over `ℂ`.

## Uniqueness of the Lie action

`IsHarrisUnitarySmoothQuotientDifferential.eq` proves that two Lie actions `π`, `π'` on `S∞`
with `IsHarrisUnitarySmoothQuotientDifferential n I d Δ` are equal. Let `X` be an element of
the complex Lie algebra whose matrix tuple lies in the real Lie model `HarrisUnitaryLieModel
n I d`, and let `Y` be that model element. The exponential curve
`t ↦ harrisUnitaryExp n I d (t • Y)` has tangent vector `X` (Library:
`isHarrisUnitaryTangent_exp`). For every smooth `f` and every point `q` of the quotient, both
`(π X f)(q)` and `(π' X f)(q)` are the derivative at `0` of
`t ↦ f(q · exp(t Y))`. By uniqueness of derivatives, `π X = π' X`. These `X` span the
complex Lie algebra over `ℂ` (Library: `harrisUnitaryLieModel_span`, module
`Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction`). The underlying linear maps of `π`
and `π'` therefore agree everywhere (`LinearMap.ext_on`), and so do the Lie homomorphisms.

## The finiteness theorem

The argument is written in two steps. First,
`harrisUnitarySmoothCohomologyFinite_of_convexCoverCechExact` proves
`HarrisUnitarySmoothCohomologyFiniteStatement n I d` for all `n`, `I`, `d` from the
exactness of the ordered Čech complex of convex open covers with convex union,
`ConvexCoverCechExactStatement` (module `Langlands.Analysis.ConvexCoverCechStatement`), taken
as a hypothesis at universe level `0`. Second, `harrisUnitarySmoothCohomologyFinite` supplies
that hypothesis with the theorem `convexCoverCechExact` (module
`Langlands.Analysis.ConvexCoverCechExact`, instantiated at universe level `0`), so the final
theorem has no premise beyond the published hypotheses of the statement. The first step runs
as follows (Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
2nd ed., VII.2, printed pp. 139–142; registered source
`borel-wallach-2000-continuous-cohomology-2nd-ed`):

1. The Library theorem `harrisUnitarySmoothGroupCohomology` (module
   `Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison`; Borel–Wallach VII.2.7,
   printed p. 142) provides a Lie action `π₀` with the differential property and, for
   every `q`, a linear isomorphism from the group cohomology
   `groupCohomology (Rep.of (ρ.comp Δ.subtype)) q` to the relative cohomology for `π₀`. By
   uniqueness `π = π₀`.
2. Writing `n = r + 1`, `finite_groupCohomology_harrisBall` (module
   `Langlands.Shimura.Unitary.HarrisUnitaryBallCechCover`) proves that this group cohomology
   is finite-dimensional. Its proof uses a `Δ`-equivariant cover of the negative-line ball by
   convex Bergman balls, together with the Čech exactness statement.
3. Finite-dimensionality transfers along the isomorphism (`Module.Finite.equiv`).

Borel–Wallach VII.3.2(6), printed p. 144, states the finiteness of `H^*(Δ; W)` for the
coefficients considered there. Its proof observes that this space is the cohomology of the
compact, locally contractible quotient with coefficients in a local system. Here a convex
`Δ`-equivariant cover of the ball and the Čech exactness statement take the place of that
topological input, for arbitrary finite-dimensional coefficients restricted from `G¹`. No
torsion-free subgroup of finite index is needed.
