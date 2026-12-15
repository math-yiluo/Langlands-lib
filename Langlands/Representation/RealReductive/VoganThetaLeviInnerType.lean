import Langlands.Representation.RealReductive.InvariantRealGrading
import Langlands.Representation.RealReductive.VoganInducingPrincipalSeries

/-! # Inner type of the real Levi of a theta-stable parabolic -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open private compactAdjointEigenspace from Langlands.Representation.RealReductive.Vogan.ThetaParabolic
open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

theorem RealReductiveSubgroup.complexAdjoint_inclusion {S : Subgroup G}
    (D : RealReductiveSubgroup R S) (g : S) (x : D.group.complexLieAlgebra) :
    R.complexAdjoint (g : G) (D.complexInclusion x) =
    D.complexInclusion (D.group.complexAdjoint g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [RealReductiveGroup.complexAdjoint_tmul, RealReductiveSubgroup.complexInclusion_tmul]
    congr 1
    apply Subtype.ext
    change (R.adjoint (g : G) (D.lieInclusion y) : A) = (D.group.adjoint g y : A)
    rw [R.coe_adjoint_apply, D.group.coe_adjoint_apply, D.toUnits_eq]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- A grading element of the form `iZ` with `Z` in the compact algebra. -/
def gradingElement : R.complexLieAlgebra :=
  Complex.I ⊗ₜ[ℝ] (Q.compactGrading.choose : R.lieAlgebra)

local notation "D" => LieAlgebra.ad ℂ R.complexLieAlgebra Q.gradingElement

private theorem grading_eigenspace (c : ℝ) :
    compactAdjointEigenspace R Q.compactGrading.choose c = (D).eigenspace (c : ℂ) := by
  ext x
  rw [compactAdjointEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.smul_apply, LinearMap.id_apply, Module.End.mem_eigenspace_iff]
  rfl

theorem grading_span : (⨆ c : ℝ, (D).eigenspace (c : ℂ)) = ⊤ :=
  by simpa only [Q.grading_eigenspace] using Q.compactGrading.choose_spec.1

theorem grading_zero : LinearMap.range Q.levi.complexInclusion.toLinearMap = LinearMap.ker (D) := by
  have h : LinearMap.range Q.levi.complexInclusion.toLinearMap = (D).eigenspace ((0 : ℝ) : ℂ) :=
    by simpa only [Q.grading_eigenspace] using Q.compactGrading.choose_spec.2.1
  simpa only [Complex.ofReal_zero, Module.End.eigenspace_zero] using h

theorem grading_nonnegative : RealGrading.nonnegativePart (D) = Q.lie.toSubmodule := by
  have hpos : (LinearMap.ker Q.projection.toLinearMap).map Q.lie.toSubmodule.subtype =
      ⨆ c : {c : ℝ // 0 < c}, (D).eigenspace (c.val : ℂ) := by
    simpa only [Q.grading_eigenspace] using Q.compactGrading.choose_spec.2.2
  have hz : LinearMap.range Q.levi.complexInclusion.toLinearMap = (D).eigenspace ((0 : ℝ) : ℂ) :=
    by simpa only [Q.grading_eigenspace] using Q.compactGrading.choose_spec.2.1
  refine le_antisymm (iSup_le fun c => ?_) ?_
  · rcases eq_or_lt_of_le c.property with h | h
    · rw [← h, ← hz]
      rintro _ ⟨x, rfl⟩
      exact Q.leviInLie x
    · refine (le_iSup (fun a : {a : ℝ // 0 < a} => (D).eigenspace (a.val : ℂ)) ⟨c, h⟩).trans ?_
      rw [← hpos]
      rintro _ ⟨x, _, rfl⟩
      exact x.property
  · have hz' : LinearMap.range Q.levi.complexInclusion.toLinearMap ≤ RealGrading.nonnegativePart (D) := by
      rw [hz]
      exact le_iSup (fun a : {a : ℝ // 0 ≤ a} => (D).eigenspace (a.val : ℂ)) ⟨0, le_rfl⟩
    have hp : (LinearMap.ker Q.projection.toLinearMap).map Q.lie.toSubmodule.subtype ≤
        RealGrading.nonnegativePart (D) := by
      rw [hpos]
      exact iSup_le fun c => le_iSup (fun a : {a : ℝ // 0 ≤ a} => (D).eigenspace (a.val : ℂ))
        ⟨c, c.prop.le⟩
    intro x hx
    let X : Q.lie := ⟨x, hx⟩
    let Y := Q.projection X
    have hsub : x - Q.levi.complexInclusion Y ∈ RealGrading.nonnegativePart (D) := by
      refine hp ⟨X - Q.leviToLie Y, ?_, rfl⟩
      change Q.projection (X - ⟨_, Q.leviInLie Y⟩) = 0
      rw [map_sub, Q.projectionOnLevi, sub_self]
    simpa only [sub_add_cancel] using (RealGrading.nonnegativePart (D)).add_mem hsub
      (show Q.levi.complexInclusion Y ∈ RealGrading.nonnegativePart (D) from hz' ⟨Y, rfl⟩)

theorem leviInclusion_injective : Function.Injective Q.levi.complexInclusion := by
  intro x y h
  rw [← Q.projectionOnLevi x, ← Q.projectionOnLevi y]
  exact congrArg Q.projection (Subtype.ext h)

private theorem grading_commute (g h : R.complexLieNormalizer Q.lie) :
    ⁅R.complexAdjoint (g : G) Q.gradingElement, R.complexAdjoint (h : G) Q.gradingElement⁆ = 0 := by
  have hz : Q.gradingElement ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap := by
    rw [Q.grading_zero]
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, lie_self]
  have hin (k : R.complexLieNormalizer Q.lie) :
      R.complexAdjoint (k : G) Q.gradingElement ∈ LinearMap.ker (D) := by
    rw [← Q.grading_zero]
    obtain ⟨x, hx⟩ := hz
    exact ⟨Q.levi.group.complexAdjoint k x,
      (Q.levi.complexAdjoint_inclusion k x).symm.trans (congrArg (R.complexAdjoint (k : G)) hx)⟩
  have he : ⁅Q.gradingElement, R.complexAdjoint ((g⁻¹ * h : R.complexLieNormalizer Q.lie) : G)
      Q.gradingElement⁆ = 0 := hin (g⁻¹ * h)
  have hh := congrArg (R.complexAdjoint (g : G)) he
  rw [LieEquiv.map_lie, ← lieEquiv_mul_apply, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_inv_cancel_left, map_zero] at hh
  exact hh

/-- The real normalizer of a theta-stable parabolic inherits inner type. -/
theorem levi_isInnerType (hR : R.IsInnerType) : Q.levi.group.IsInnerType := by
  intro g
  let a := R.complexAdjoint (g : G)
  have hcomm (n m : ℕ) : ⁅(a ^ n) Q.gradingElement, (a ^ m) Q.gradingElement⁆ = 0 := by
    simpa only [a, Subgroup.coe_pow, map_pow] using Q.grading_commute (g ^ n) (g ^ m)
  have hg (x : R.complexLieAlgebra) : a x ∈ RealGrading.nonnegativePart (D) ↔
      x ∈ RealGrading.nonnegativePart (D) := by
    rw [Q.grading_nonnegative]
    exact g.property x
  obtain ⟨S, b, w, hb, hc, hker⟩ := RealGrading.exists_invariant Q.gradingElement a
    Q.grading_span hcomm hg
  have hr (Y : R.complexLieAlgebra) (hY : ⁅S, Y⁆ = 0) : ∃ X, Q.levi.complexInclusion X = Y := by
    change Y ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap
    rw [Q.grading_zero]
    exact hker Y hY
  exact inner_of_graded_inclusion R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm
    (T := S) (b := b) (w := w) hb (hR (g : G)) (LinearMap.ext hc)
    Q.levi.complexInclusion Q.leviInclusion_injective hr _ (Q.levi.complexAdjoint_inclusion g)

end VoganThetaParabolic

/-- Theta-stable data of a Vogan character have a finite inducing decomposition. -/
theorem VoganCharacterData.HasThetaStableData.inducing_decomposition
    {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
    {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν) :
    ∃ (n : ℕ) (W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair)
      (pieces : Fin n → ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair),
      γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W pieces :=
  h.exists_isInducingPrincipalSeriesDecomposition
    (Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints))

end Langlands.RealReductive
