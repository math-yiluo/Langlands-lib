import Langlands.Representation.Archimedean.FiniteIndexSquareIntegrableInductionStatement
import Langlands.Representation.Archimedean.FiniteIndexInductionCoefficients
import Langlands.Representation.Archimedean.FiniteIndexInductionConstituent
import Langlands.Representation.Archimedean.SmoothHilbertTransport

/-! # Square-integrability under induction from a normal subgroup of finite index -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [IsTopologicalGroup G] [BorelSpace G] [CompleteSpace E]

/-- A closed irreducible constituent of finite-index Hilbert induction
inherits continuity, unitarity, and square-integrable coefficients. -/
theorem finiteIndexSquareIntegrableInduction :
    FiniteIndexSquareIntegrableInductionStatement (G := G) (E := E) := by
  intro H _ _ _ _ hopen μ hhaar hright π hcont hunit hirr hLp
  let : μ.IsHaarMeasure := hhaar
  let : μ.IsMulRightInvariant := hright
  let σ := finiteIndexInducedAction H π
  obtain ⟨M, hclosed, hM, hirrM⟩ := exists_irreducible_finiteIndexInducedAction H π hunit hirr
  have hσ := isContinuousRepresentation_finiteIndexInducedAction H π hopen hcont
  have hσunit := inner_finiteIndexInducedAction H π hunit
  let action := invariantSubmoduleRepresentation σ M hM
  have hcontM := isContinuousRepresentation_invariantSubmodule σ M hM hσ
  have hunitM := inner_invariantSubmoduleRepresentation σ M hM hσunit
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (Fintype.equivFin (G ⧸ H))
  let S := M.map e.toLinearMap
  have hclosedS : IsClosed S.carrier := by
    change IsClosed (e '' (M : Set _))
    exact e.toHomeomorph.isClosedMap _ hclosed
  let T : M ≃ₗᵢ[ℂ] S := e.submoduleMap M
  let actionS := transportRepresentation T.toContinuousLinearEquiv action
  have haction (g : G) (x : S) : actionS g x = T (action g (T.symm x)) := rfl
  refine ⟨S, hclosedS, actionS, hcontM.transport T.toContinuousLinearEquiv action,
    hirrM.transport T.toContinuousLinearEquiv action, ?_, ?_⟩
  · intro g x y
    rw [haction, haction, T.inner_map_map, hunitM, T.symm.inner_map_map]
  · intro x y
    have heq : (fun g => ⟪x, actionS g y⟫_ℂ) =
        fun g : G => ⟪T.symm x, action g (T.symm y)⟫_ℂ := by
      funext g
      rw [haction]
      simpa only [T.apply_symm_apply] using T.inner_map_map (T.symm x) (action g (T.symm y))
    rw [heq]
    exact memLp_coefficient_finiteIndexInducedAction H π hopen μ hLp (T.symm x).val (T.symm y).val

end Langlands.Archimedean
