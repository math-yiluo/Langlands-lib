import Langlands.Stabilization.Conventions.TrivialTwistSpectralStatement
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Untwisting the selected discrete operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform

namespace Langlands.Stabilization.Conventions

open Analysis Analysis.OperatorIdeals GroupScheme Global Global.AdelicGroupPoints
  Global.RestrictionSplitCentre TraceFormula TraceFormula.L2Factorization
  TraceFormula.TwistedDiscrete TraceFormula.TwistedDiscrete.ProperLevi
  TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-- In the ordinary chart there is no residual central twist or determinant. -/
theorem trivialTwistSpectral : TrivialTwistSpectralStatement := by
  intro F _ _ G _ _ hG A _ _ _ B hθ hω ha hU
  have hact : B.θa = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz⟩ := (positiveCentreLogEquiv F G hG).surjective (Multiplicative.ofAdd x)
    rw [positiveCentreLogEquiv_apply] at hz
    change characterLog F G z.val = x at hz
    rw [← hz, ← B.log_θ, hθ]
    rfl
  have hξ : B.ξ = 1 := by
    apply MonoidHom.ext
    intro g
    obtain ⟨p, rfl⟩ := (intrinsicNormOneDecomposition F G hG).surjective g
    rw [intrinsicNormOneDecomposition_apply, ← positiveCentreEquiv_coe F G hG,
      map_mul, B.normOne _ p.2.property,
      B.fixed _ (positiveCentreEquiv F G hG p.1).property (by rw [hθ]; rfl), mul_one]
    rfl
  have hdet : centralDeterminant B.θa = 1 := by rw [hact, centralDeterminant_one]
  refine ⟨hact, hξ, hdet, ?_, ?_, ?_⟩
  · apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    simp [Datum.action, hξ]
  · intro x
    have hx : x ∈ LinearMap.range B.embed := by
      rw [B.range_embed, hact, sub_self, LinearMap.ker_zero]
      exact Submodule.mem_top
    obtain ⟨y, rfl⟩ := hx
    rw [B.project_embed]
  intro κ levi HP _ _ _ HQ _ _ _ P
  constructor
  · intro i
    obtain ⟨h, he⟩ := P.realizes i
    refine ⟨h, ?_⟩
    intro x g
    rw [he, transfer_apply]
    simp [point, hθ, hω, ha]
  intro _ _ _ _ d hs L V f hf t
  have ht : B.test f = t := by
    funext p g
    rw [Datum.test_apply, hdet]
    simp [t, Datum.height, ha]
  refine ⟨ht, ?_⟩
  rw [← ht]
  refine ⟨B.integrable_test hf, ?_⟩
  intro tr
  have htr (s : Label F G hs) (p : A) :
      Operators.trace s L V B P (piDisc s L V B P hf p) = tr s p := by
    dsimp only [Operators.trace, piDisc, mainOp, tr]
    congr 1
    · rw [hU]
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      have he : (levi i.1).classDet i.2.val = (levi i.1).det i.2.rep := by
        exact (congrArg (levi i.1).classDet (Quotient.out_eq i.2.val)).symm
      rw [LeviDatum.coefficient, he]
  refine ⟨htr, ?_, ?_⟩
  · intro s X
    simp only [coefficient, htr]
  · intro labels radius r
    simp only [atRadius, coefficient_zero, htr]

end Langlands.Stabilization.Conventions
