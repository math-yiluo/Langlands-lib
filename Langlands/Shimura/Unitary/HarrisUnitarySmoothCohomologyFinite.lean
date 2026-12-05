import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison
import Langlands.Shimura.Unitary.HarrisUnitaryBallCechCover
import Langlands.Analysis.ConvexCoverCechExact

/-! # Finite-dimensionality of the smooth relative cohomology of the norm-one group

For a discrete subgroup `Δ` of the norm-one group with compact left quotient, a Lie action `π`
on the smooth functions `S∞` of `Δ \ G¹` that differentiates right translation is unique
(`IsHarrisUnitarySmoothQuotientDifferential.eq`): along the exponential curve of an element of
the real Lie model, the derivative at `0` determines `π`, and the real Lie model spans the
complex Lie algebra. The smooth comparison theorem identifies the relative cohomology
`H^q(𝔤, K; S∞ ⊗ W)` of this action with the group cohomology `H^q(Δ; W)`, and the latter is
finite-dimensional by the Čech argument on the negative-line ball
(`finite_groupCohomology_harrisBall`). The argument is first written with the exactness of the
ordered Čech complex of convex open covers with convex union as a hypothesis
(`harrisUnitarySmoothCohomologyFinite_of_convexCoverCechExact`); the theorem
`convexCoverCechExact` (module `Langlands.Analysis.ConvexCoverCechExact`) discharges it, which
proves `HarrisUnitarySmoothCohomologyFiniteStatement` (`harrisUnitarySmoothCohomologyFinite`).
See `HarrisUnitarySmoothCohomologyFinite.md`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie action on the smooth functions of `Δ \ G¹` differentiating right translation is
unique. -/
theorem IsHarrisUnitarySmoothQuotientDifferential.eq {n : ℕ} {I : Type} [Fintype I]
    [DecidableEq I] {d : I} {Δ : Subgroup (HarrisUnitaryGroup n I d)}
    {π π' : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (hπ' : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π') : π = π' := by
  have hlin : (π : HarrisUnitaryLieAlgebra n I →ₗ[ℂ]
      Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)) = π' := by
    refine LinearMap.ext_on (harrisUnitaryLieModel_span (n := n) (I := I) (d := d)) ?_
    intro X hX
    let Y : HarrisUnitaryLieModel n I d := ⟨X.matrices, hX⟩
    have hY : HarrisUnitaryLieAlgebra.mk (Y : I → Matrix (Fin n) (Fin n) ℂ) = X :=
      HarrisUnitaryLieAlgebra.ext rfl
    have hT := isHarrisUnitaryTangent_exp Y
    rw [hY] at hT
    refine LinearMap.ext fun f => Subtype.ext (funext fun q => ?_)
    exact (hπ _ X hT f q).unique (hπ' _ X hT f q)
  exact LieHom.ext fun X => LinearMap.congr_fun hlin X

/-- Finite-dimensionality of the smooth relative cohomology `H^q(𝔤, K; S∞ ⊗ W)`, given
exactness of the ordered Čech complex of convex open covers with convex union. -/
theorem harrisUnitarySmoothCohomologyFinite_of_convexCoverCechExact
    (hcech : ConvexCoverCechExactStatement.{0, 0, 0}) (n : ℕ) (I : Type) [Fintype I]
    [DecidableEq I] (d : I) : HarrisUnitarySmoothCohomologyFiniteStatement n I d := by
  intro hn Δ hdisc hcpt π hπ W _ _ _ ρ ξ hξ q
  obtain ⟨π₀, hπ₀, hiso⟩ := harrisUnitarySmoothGroupCohomology n I d hn Δ hdisc hcpt
  obtain rfl := hπ.eq hπ₀
  obtain ⟨e⟩ := hiso W ρ ξ hξ q
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have := finite_groupCohomology_harrisBall Δ hcech (ρ.comp Δ.subtype) q
  exact Module.Finite.equiv e

/-- Finite-dimensionality of the smooth relative cohomology `H^q(𝔤, K; S∞ ⊗ W)` of `Δ \ G¹`
with coefficients restricted from a finite-dimensional representation of `G¹`. -/
theorem harrisUnitarySmoothCohomologyFinite (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (d : I) : HarrisUnitarySmoothCohomologyFiniteStatement n I d :=
  harrisUnitarySmoothCohomologyFinite_of_convexCoverCechExact convexCoverCechExact.{0, 0, 0}
    n I d

end Langlands.Shimura
