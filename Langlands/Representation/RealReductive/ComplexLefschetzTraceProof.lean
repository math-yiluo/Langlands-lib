import Langlands.Representation.RealReductive.ComplexGroupLefschetzComparisonProof
import Langlands.Representation.RealReductive.ComplexLefschetzTraceStatement
import Langlands.Representation.RealReductive.InnerTypeProof
import Langlands.Representation.RealReductive.Instances.GLComplexConnectedRealPointsProof
import Langlands.Representation.RealReductive.LefschetzFunctionCenterFixedProof
import Langlands.Representation.RealReductive.TwistedConjugacyInKProof

/-! # Construction of the Lefschetz trace function in complex matrix coordinates -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

universe w w₂

private theorem complexMatrix_isConnectedRealPoints (n : ℕ)
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)) (hR : ∀ g, R.toUnits g = g) :
    R.IsConnectedRealPoints := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let c : M →ₐ[ℝ] MatrixAlgebra n := (AlgEquiv.funUnique ℝ Unit M).symm.toAlgHom
  let e : MatrixAlgebra n ≃ₐ[ℝ] M := AlgEquiv.funUnique ℝ Unit M
  have hTop : R.toUnits.range = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun g => ⟨g, hR g⟩
  have hHull : R.hull = ⊤ := top_le_iff.mp (hTop ▸ R.range_le)
  refine ⟨hTop.trans hHull.symm, ?_⟩
  let cUnits : Mˣ →* (MatrixAlgebra n)ˣ := Units.map c.toMonoidHom
  let f (g : (glComplex n).hull) : R.hull := ⟨cUnits g, by rw [hHull]; exact Subgroup.mem_top _⟩
  have hf : Continuous f :=
    ((Units.continuous_map (IsModuleTopology.continuous_of_linearMap c.toLinearMap)).comp
      continuous_subtype_val).subtype_mk _
  have hf₁ : f 1 = 1 := Subtype.ext cUnits.map_one
  intro p hp
  let q (x : M) := p (c x)
  have hq : q ∈ polynomialFunctions M := by
    induction hp using Algebra.adjoin_induction with
    | mem l hl =>
      obtain ⟨l, rfl⟩ := hl
      exact dual_mem_polynomialFunctions (l.comp c.toLinearMap)
    | algebraMap a => exact const_mem_polynomialFunctions a
    | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  intro hzero g hg
  have hqZero : ∀ u ∈ connectedComponent (1 : (glComplex n).hull), q (u : Mˣ) = 0 := by
    intro u hu
    have hfu := hf.mapsTo_connectedComponent 1 hu
    rw [hf₁] at hfu
    exact hzero (f u) hfu
  have h := (glComplexConnectedRealPoints n).2 q hq hqZero (Units.map e.toMonoidHom g)
    (by rw [glComplex.hull_eq]; exact Subgroup.mem_top _)
  change p (e.symm (e (g : MatrixAlgebra n))) = 0 at h
  simpa only [AlgEquiv.symm_apply_apply] using h

set_option maxHeartbeats 600000 in
/-- The complex group is of inner type, so the centre-fixed construction applies.
Its output is transported to matrix tests and to the specified Haar measure. -/
theorem complexLefschetzTrace (n : ℕ) : ComplexLefschetzTraceStatement.{w, w₂} n := by
  intro σ J hJ hσ R hR hdag hForm hMultiplier hPrinciple dθ hdθ F hFd ρF dF hF
    θF hθF hθF₂ θFK hθFK μG hμG W hW
  have hInner := connectedRealPointsInnerType (MatrixAlgebra n) (ComplexGroup n) R
    (complexMatrix_isConnectedRealPoints n R hR)
  have hCenter (k : R.maximalCompact) : ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint k z = z :=
    innerTypeEnvelopingCenter (MatrixAlgebra n) (ComplexGroup n) R hInner k
  have hComm (X : MatrixAlgebra n) : σ (R.dagger X) = R.dagger (σ X) := by
    rw [hdag, hdag, compactInvolution_apply_eq_star, compactInvolution_apply_eq_star]
    funext u
    cases u
    simp only [hσ, Pi.star_apply, star_mul, star_star, hJ, mul_assoc]
  let θ := σ.inverseUnits.toMonoidHom
  have hθ (g : ComplexGroup n) : R.toUnits (θ g) = (σ.units (R.toUnits g))⁻¹ := by
    rw [hR, hR]
    rfl
  obtain ⟨hK, hTest, hBiFinite, hHaar⟩ := complexGroupLefschetzComparison.{w} n R hR hdag
  obtain ⟨μ, hμ, _, hTrace⟩ := hHaar μG hμG
  have hW' : W ∈ nhdsSet (R.maximalCompact : Set (ComplexGroup n)) := by rwa [hK]
  obtain ⟨φ, hSmooth, hCompact, hSupp, hTranslate, hφ⟩ :=
    lefschetzFunctionCenterFixed.{0, 0, w, w₂} R hCenter hForm hMultiplier hPrinciple
    σ hComm θ hθ dθ hdθ F hFd ρF dF hF θF hθF hθF₂ θFK hθFK μ hμ W hW'
  refine ⟨φ, hTest φ hSmooth hCompact, hBiFinite φ hTranslate, hSupp, ?_⟩
  intro V hAdm ρK dρ hHC hLength I hI hI₂ IK hIK
  obtain ⟨e, he, hTr⟩ := hφ V hAdm ρK dρ hHC hLength I hI hI₂ IK hIK
  exact ⟨e, he, (hTrace V φ I e).mp hTr⟩

end Langlands.RealReductive
