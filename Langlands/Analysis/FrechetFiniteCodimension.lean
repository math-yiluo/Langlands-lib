import Langlands.Analysis.FrechetOpenMapping
import Mathlib.Algebra.Module.Projective
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Closed ranges of finite codimension in Fréchet spaces -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

/-- A continuous real-linear map has closed range if its algebraic cokernel is
finite-dimensional and its domain and target satisfy the Fréchet open mapping hypotheses. -/
theorem isClosed_range_of_finite_cokernel
    {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [FirstCountableTopology E] [CompleteSpace E]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [FirstCountableTopology F] [T2Space F] [BaireSpace F]
    (T : E →L[ℝ] F) [Module.Finite ℝ (F ⧸ T.toLinearMap.range)] : IsClosed (Set.range T) := by
  let R := T.toLinearMap.range
  let Q := F ⧸ R
  let Coord := Fin (Module.finrank ℝ Q) → ℝ
  let e : Coord ≃ₗ[ℝ] Q := (Module.finBasis ℝ Q).equivFun.symm
  obtain ⟨S, hS⟩ := R.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr R.mkQ_surjective)
  let s : Coord →L[ℝ] F :=
    ⟨S.comp e.toLinearMap, (S.comp e.toLinearMap).continuous_of_finiteDimensional⟩
  let p : F →ₗ[ℝ] Coord := e.symm.toLinearMap.comp R.mkQ
  have hker (y : F) : p y = 0 ↔ y ∈ R := by
    change e.symm (R.mkQ y) = 0 ↔ y ∈ R
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hs (c : Coord) : p (s c) = c := by
    have he := LinearMap.congr_fun hS (e c)
    change R.mkQ (S (e c)) = e c at he
    change e.symm (R.mkQ (S (e c))) = c
    rw [he, e.symm_apply_apply]
  let A : E × Coord →L[ℝ] F := T.comp (ContinuousLinearMap.fst ℝ E Coord) +
    s.comp (ContinuousLinearMap.snd ℝ E Coord)
  have hA (z : E × Coord) : p (A z) = z.2 := by
    change p (T z.1 + s z.2) = z.2
    have hz : p (T z.1) = 0 := (hker _).2 ⟨z.1, rfl⟩
    rw [map_add, hz, hs, zero_add]
  have hsurj : Function.Surjective A := by
    intro y
    have hm : p (y - s (p y)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨x, hx⟩ := (hker _).mp hm
    refine ⟨(x, p y), ?_⟩
    change T x + s (p y) = y
    exact (congrArg (fun z => z + s (p y)) hx).trans (sub_add_cancel _ _)
  have hopen := frechetOpenMapping (E × Coord) F A hsurj
  apply (hopen.isQuotientMap A.continuous hsurj).isClosed_preimage.mp
  have he : A ⁻¹' Set.range T = Prod.snd ⁻¹' {(0 : Coord)} := by
    ext z
    change A z ∈ R ↔ z.2 = 0
    rw [← hker, hA]
  rw [he]
  exact isClosed_singleton.preimage continuous_snd

end Langlands.Analysis
