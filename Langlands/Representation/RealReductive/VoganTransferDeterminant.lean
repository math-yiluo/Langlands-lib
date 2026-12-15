import Langlands.Representation.RealReductive.VoganCommonCompactCartan
import Langlands.Representation.RealReductive.KoszulKMatrix

/-! # The determinant character for compact transfer -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v

private theorem matrix_det_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) (h : F 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => F t i j) (D i j) 0) :
    HasDerivAt (fun t => (F t).det) D.trace 0 := by
  classical
  let a (σ : Equiv.Perm ι) := (↑(Equiv.Perm.sign σ) : ℤ) • (1 : ℂ)
  have hσ (σ : Equiv.Perm ι) : HasDerivAt (fun t => a σ * ∏ i, F t (σ i) i)
      (if σ = 1 then D.trace else 0) 0 := by
    have hp := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hd (σ i) i).const_mul (a σ)
    rw [h] at hp
    by_cases hs : σ = 1
    · subst σ
      simpa [a,Matrix.trace,Matrix.one_apply] using hp
    have hz (i : ι) : ∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) (σ j) j = 0 := by
      obtain ⟨k,hk⟩ : ∃ k, σ k ≠ k := by
        by_contra! hn
        exact hs (Equiv.ext hn)
      by_cases hi : k = i
      · subst k
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
          (by simp [σ.injective.ne hk])
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
        (by simp [hk])
    simpa only [hz,zero_smul,Finset.sum_const_zero,mul_zero,ite_eq_right hs] using hp
  have hall := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => hσ σ
  simpa [Matrix.det_apply',a, zsmul_eq_mul] using hall

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

local notation "V" => Q.noncompactNilradical

/-- Action of the compact Levi on the noncompact part of the nilradical. -/
def transferAction : Q.levi.group.maximalCompact →* Module.End ℂ (V) where
  toFun k := (R.pairAdjoint (Q.levi.compactInclusion k)).restrict
    (Q.pairAdjoint_mem_noncompactNilradical k)
  map_one' := by
    ext x
    simp
  map_mul' k l := by
    ext x
    simp

/-- Determinant twist of a compact Levi type. -/
def transferDeterminant : Q.levi.group.maximalCompact →* ℂ :=
  LinearMap.det.comp Q.transferAction

/-- Trace on the noncompact part of the nilradical. -/
def transferTrace : Module.Dual ℂ Q.levi.group.kAlgebra :=
  (LinearMap.trace ℂ (V)).comp
    ({ toFun := fun X => (LieAlgebra.ad ℂ R.complexLieAlgebra
        (Q.levi.complexInclusion X)).restrict (Q.lie_mem_noncompactNilradical X)
       map_add' := by intros; ext; simp; rfl
       map_smul' := by intros; ext; simp; rfl } : Q.levi.group.kAlgebra →ₗ[ℂ] Module.End ℂ (V))

theorem compactInclusion_oneParameter (X : Q.levi.group.realKAlgebra) (t : ℝ) :
    Q.levi.compactInclusion (Q.levi.group.maximalCompactOneParameter X.property t) =
      R.maximalCompactOneParameter (Q.realCompactInclusion X).property t := by
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  have he := Q.levi.group.coe_toUnits_exp (t • (X : Q.levi.group.lieAlgebra))
  rw [Q.levi.toUnits_eq] at he
  exact he.trans (R.coe_toUnits_exp (t • (Q.realCompactInclusion X : R.lieAlgebra))).symm

theorem hasDerivAt_transferDeterminant (X : Q.levi.group.realKAlgebra) :
    HasDerivAt (fun t => Q.transferDeterminant
      (Q.levi.group.maximalCompactOneParameter X.property t))
      (Q.transferTrace (Q.levi.group.compactTmul 1 X)) 0 := by
  let b := Module.finBasis ℂ (V)
  let g := Q.levi.group.maximalCompactOneParameter X.property
  let H := Q.levi.group.compactTmul 1 X
  let D := (LieAlgebra.ad ℂ R.complexLieAlgebra
    (Q.levi.complexInclusion H)).restrict (Q.lie_mem_noncompactNilradical H)
  change HasDerivAt (fun t => LinearMap.det (Q.transferAction (g t))) (LinearMap.trace ℂ (V) D) 0
  simp_rw [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace ℂ b]
  apply matrix_det_deriv
  · have h : g 0 = 1 := (Q.levi.group.isPairTangent_maximalCompactOneParameter X.property).1
    simp [h]
  intro i j
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (b.coord i)
  have he (t : ℝ) : LinearMap.toMatrix b b (Q.transferAction (g t)) i j =
      φ (R.complexAdjoint (R.exp (t • (Q.realCompactInclusion X : R.lieAlgebra))) (b j)) := by
    rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,← hφ]
    change φ (R.pairAdjoint (Q.levi.compactInclusion (g t)) (b j)) = _
    rw [Q.compactInclusion_oneParameter,pairAdjoint_eq_complexAdjoint]
    rfl
  simp_rw [he]
  rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,← hφ]
  exact R.hasDerivAt_complexAdjoint_exp_smul_coefficient (Q.realCompactInclusion X) (b j) φ

end Langlands.RealReductive.VoganThetaParabolic
