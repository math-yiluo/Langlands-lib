import Langlands.Representation.RealReductive.VoganWeightGrading
import Langlands.Representation.RealReductive.VoganCompactGradingConstruction
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # The theta-stable parabolic of a Vogan character -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCharacterData

open RealGrading
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)

local notation "T" => Complex.I ⊗ₜ[ℝ] (γ.gradingGenerator : R.lieAlgebra)
local notation "D" => LieAlgebra.ad ℂ R.complexLieAlgebra (T)
local notation "W" => Module.Dual ℂ γ.cartan.complexLie

theorem rootDegree_zero : γ.rootDegree 0 = 0 := by simp [rootDegree]

theorem rootSpace_le_grading (α : W) :
    γ.cartan.rootSpace α ≤ Module.End.eigenspace (D) (γ.rootDegree α : ℂ) := by
  by_cases he : γ.cartan.rootSpace α = ⊥
  · rw [he]; exact bot_le
  let K := γ.cartan.compactDual γ.weight
  let H := γ.cartan.ofReal ⟨K,K.2.1⟩
  have hr : (α H).re = 0 := by
    by_cases h : α = 0
    · rw [h]; rfl
    exact (show γ.cartan.IsRoot α from ⟨h,he⟩).re_eq_zero K
  have hd : Complex.I * α H = (γ.rootDegree α : ℂ) := by
    apply Complex.ext
    · rw [Complex.I_mul_re, Complex.ofReal_re]; rfl
    · rw [Complex.I_mul_im, hr, Complex.ofReal_im]
  have ht : T = Complex.I • (H : R.complexLieAlgebra) := by
    simp only [H, VoganCartan.ofReal, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  intro X hX
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, ht,
    smul_lie (R := ℂ) Complex.I (H : R.complexLieAlgebra) X, hX H, smul_smul, hd]

theorem grading_span : (⨆ c : ℝ, Module.End.eigenspace (D) (c : ℂ)) = ⊤ := by
  rw [eq_top_iff, ← γ.cartan.iSup_rootSpace_eq_top]
  exact iSup_le fun α => le_iSup_of_le (γ.rootDegree α) (γ.rootSpace_le_grading α)

/-- To contain one degree, a subspace need only contain the nontrivial weight spaces
of that degree, including weight zero when the degree is zero. -/
theorem grading_le {c : ℝ} {S : Submodule ℂ R.complexLieAlgebra}
    (h : ∀ α : W, γ.cartan.rootSpace α ≠ ⊥ → γ.rootDegree α = c → γ.cartan.rootSpace α ≤ S) :
    Module.End.eigenspace (D) (c : ℂ) ≤ S := by
  let M := Module.End.eigenspace (D) (c : ℂ)
  let N := ⨆ (b : ℂ) (_ : b ≠ (c : ℂ)), Module.End.eigenspace (D) b
  have he : ⊤ ≤ (M ⊓ S) ⊔ N := by
    rw [← γ.cartan.iSup_rootSpace_eq_top]
    refine iSup_le fun α => ?_
    by_cases h₀ : γ.cartan.rootSpace α = ⊥
    · rw [h₀]; exact bot_le
    by_cases ha : γ.rootDegree α = c
    · refine le_sup_of_le_left (le_inf ?_ (h α h₀ ha))
      unfold M
      rw [← ha]
      exact γ.rootSpace_le_grading α
    · exact le_sup_of_le_right (le_iSup₂_of_le (γ.rootDegree α : ℂ)
        (Complex.ofReal_injective.ne ha) (γ.rootSpace_le_grading α))
  intro X hX
  obtain ⟨Y,hY,Z,hZ,rfl⟩ := Submodule.mem_sup.mp (he (Submodule.mem_top : X ∈ ⊤))
  have hz : Z ∈ M := by simpa using M.sub_mem hX hY.1
  have heZ : Z = 0 := Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep (D) c) Z hz hZ
  rw [heZ, add_zero]
  exact hY.2

theorem isParabolicRoot_iff (α : W) :
    γ.cartan.IsParabolicRoot γ.weight α ↔ γ.cartan.IsRoot α ∧ 0 < γ.rootDegree α := by
  constructor
  · rintro ⟨h,X,hX,hp⟩
    obtain ⟨c,hc,he⟩ := γ.compactWeight_coroot h hX
    rw [he, Complex.ofReal_re] at hp
    exact ⟨h,pos_of_mul_pos_right hp hc.le⟩
  · rintro ⟨h,hp⟩
    obtain ⟨X,hX⟩ := h.existsUnique_coroot.exists
    obtain ⟨c,hc,he⟩ := γ.compactWeight_coroot h hX
    exact ⟨h,X,hX,by rw [he, Complex.ofReal_re]; exact mul_pos hc hp⟩

theorem zeroCoroot_iff {α : W} (h : γ.cartan.IsRoot α) :
    (∃ X, γ.cartan.IsCoroot α X ∧ γ.cartan.compactWeight γ.weight X = 0) ↔
      γ.rootDegree α = 0 := by
  constructor
  · rintro ⟨X,hX,h0⟩
    obtain ⟨c,hc,he⟩ := γ.compactWeight_coroot h hX
    rw [he, Complex.ofReal_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_left hc.ne'
  · intro h0
    obtain ⟨X,hX⟩ := h.existsUnique_coroot.exists
    obtain ⟨c,_,he⟩ := γ.compactWeight_coroot h hX
    exact ⟨X,hX,by rw [he,h0,mul_zero,Complex.ofReal_zero]⟩

/-- The parabolic defined by the compact restriction of the Vogan weight. -/
def thetaParabolic : VoganThetaParabolic R :=
  R.thetaParabolicOfGrading γ.gradingGenerator (connectedRealPointsInnerType A G R
    γ.connectedRealPoints) γ.grading_span

theorem thetaParabolic_hasRootGeometry : γ.thetaParabolic.HasRootGeometry γ.cartan γ.weight := by
  refine ⟨γ.finiteRoots, fun α h => ⟨h.existsUnique_coroot.exists, fun X hX => ?_⟩, ?_, ?_⟩
  · obtain ⟨c,_,he⟩ := γ.compactWeight_coroot h hX
    rw [he, Complex.ofReal_im]
  · rw [thetaParabolic, RealReductiveGroup.thetaParabolicOfGrading_levi,
      ← Module.End.eigenspace_zero, ← Complex.ofReal_zero]
    apply le_antisymm
    · apply γ.grading_le
      intro α hα he
      by_cases h : α = 0
      · rw [h,γ.cartan.rootSpace_zero]; exact le_sup_left
      have hr : γ.cartan.IsRoot α := ⟨h,hα⟩
      exact le_sup_of_le_right (le_iSup₂_of_le α ⟨hr,(γ.zeroCoroot_iff hr).mpr he⟩ le_rfl)
    · refine sup_le ?_ (iSup_le fun α => iSup_le fun h => ?_)
      · simpa only [γ.cartan.rootSpace_zero, γ.rootDegree_zero] using γ.rootSpace_le_grading 0
      · simpa only [(γ.zeroCoroot_iff h.1).mp h.2] using γ.rootSpace_le_grading α
  · rw [thetaParabolic, RealReductiveGroup.thetaParabolicOfGrading_nilradical, positivePart]
    apply le_antisymm
    · refine iSup_le fun c => γ.grading_le fun α hα he => ?_
      have hp : 0 < γ.rootDegree α := he.symm ▸ c.2
      have hn : α ≠ 0 := fun h => hp.ne (by rw [h,γ.rootDegree_zero])
      exact le_iSup₂_of_le α ((γ.isParabolicRoot_iff α).mpr ⟨⟨hn,hα⟩,hp⟩) le_rfl
    · refine iSup_le fun α => iSup_le fun h => ?_
      exact le_iSup_of_le (⟨γ.rootDegree α,((γ.isParabolicRoot_iff α).mp h).2⟩ : {c : ℝ // 0 < c})
        (γ.rootSpace_le_grading α)

/-- The real Cartan is contained in the Levi of any parabolic with this root geometry. -/
theorem cartan_mem_levi {Q : VoganThetaParabolic R} (h : Q.HasRootGeometry γ.cartan γ.weight)
    (X : R.lieAlgebra) (hX : X ∈ γ.cartan.lie) : (X : A) ∈ Q.levi.group.lieAlgebra := by
  have hm : (1 : ℂ) ⊗ₜ[ℝ] X ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap := by
    rw [h.2.2.1]
    exact Submodule.mem_sup_left (γ.cartan.ofReal ⟨X,hX⟩).property
  obtain ⟨Y,hY⟩ := hm
  obtain ⟨U,V,rfl⟩ := Q.levi.group.exists_eq_one_tmul_add_I_tmul Y
  have hu : Q.levi.lieInclusion U = X := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hY
  rw [← hu]
  exact U.2

end Langlands.RealReductive.VoganCharacterData
