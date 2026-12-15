import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.ConnectedIrreducibleLimitCoefficientsProof
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitIrreducibleProof
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedStatement
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility

/-! # Temperedness of unitary limits with nondegenerate parameters -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- A unitary limit of discrete series with nondegenerate data on a connected group
is tempered for every Haar measure on the norm-one group. -/
theorem connectedNondegenerateLimitTempered :
    ConnectedNondegenerateLimitTemperedStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R _ _ μ _ 𝔥 lam Δ δ hLim hND hU
  have hAdm := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hLim
  have hδ : δ.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := δ.toFrechet) hAdm
      (isHarishChandraModuleOf_harishChandra R δ.toFrechet)).mpr
        (connectedNondegenerateLimitIrreducible 𝔸 G R 𝔥 lam Δ δ hLim hND)
  have hB := connectedIrreducibleLimitCoefficients 𝔸 G R μ 𝔥 lam Δ δ hLim hδ
  have hU₀ : IsUnitaryOnZeroGroup R δ := fun g => hU g
  refine ⟨hU₀, ?_⟩
  intro p hp x hx y hy
  exact hB y hy (innerSL ℂ x) (isKBifiniteFunction_coefficient δ hU₀ x y hx hy) p hp

end Langlands.RealReductive
