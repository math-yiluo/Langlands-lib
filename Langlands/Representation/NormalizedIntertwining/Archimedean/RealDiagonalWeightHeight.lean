import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalWeightCharacter

/-! # Height matrices of a parabolic and its Levi projection -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open VoganThetaParabolic JacquetTranslation
open private lie_diagonal_matrixSingle from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (C : ModuleRep.{0,0,0} (glReal n).harishChandraPair)
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "ρ" => ModuleRep.lieAction C
local notation "D" => translationDiagonalLie σ hσ (fun i => (e i : ℂ))

variable {I : Type} [Fintype I] (b : Module.Basis I ℂ C.Space) (g : I → ℤ)
  (hg : ∀ v, C.lieAction (translationDiagonalLie σ hσ (fun i => (e i : ℂ))) (b v) = (g v : ℂ) • b v)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private def heightEntry (v u : I) : M →ₗ[ℂ] ℂ :=
  ((LinearMap.proj v).comp b.equivFun.toLinearMap).comp
    ((LinearMap.applyₗ (R := ℂ) (b u)).comp ((ρ).toLinearMap.comp (E).symm.toLinearEquiv.toLinearMap))

local notation "L" => heightEntry σ hσ C b

include hg in
private theorem heightEntry_shift (v u : I) (i j : Fin n) (a : ℂ)
    (h : L v u (Matrix.single i j a) ≠ 0) : g v = g u + (e i - e j) := by
  let Y := (E).symm (Matrix.single i j (1 : ℂ))
  have hn : b.equivFun (ρ Y (b u)) v ≠ 0 := by
    intro he
    apply h
    rw [show Matrix.single i j a = a • Matrix.single i j (1 : ℂ) by simp [Matrix.smul_single],map_smul]
    change a * b.equivFun (ρ Y (b u)) v = 0
    rw [he,mul_zero]
  have hLie : ⁅D, Y⁆ = ((e i : ℂ) - (e j : ℂ)) • Y := by
    change ⁅(E).symm (Matrix.diagonal fun k => (e k : ℂ)), Y⁆ = _
    rw [← LieEquiv.map_lie,lie_diagonal_matrixSingle,map_smul]
  have hh := LinearMap.congr_fun ((ρ).map_lie D Y) (b u)
  rw [hLie,map_smul,LinearMap.smul_apply,Ring.lie_def,LinearMap.sub_apply] at hh
  have hy : ρ D (ρ Y (b u)) = ((e i : ℂ) - (e j : ℂ)) • ρ Y (b u) + ρ Y (ρ D (b u)) :=
    sub_eq_iff_eq_add.mp hh.symm
  have he := realDiagonalWeightCoordinate b (ρ D) (fun t => (g t : ℂ)) hg (ρ Y (b u)) v
  rw [hy,hg,map_smul,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,← add_mul] at he
  have hk := (mul_right_cancel₀ hn he).symm
  rw [add_comm] at hk
  exact_mod_cast hk

include hg in
private theorem heightEntry_diagonal (v u : I) (A : M) :
    L v u (blockDiagonalPart ℂ e A) = if g v = g u then L v u A else 0 := by
  classical
  have hs (Z : M) : L v u Z = ∑ i, ∑ j, L v u (Matrix.single i j (Z i j)) := by
    simp only [← map_sum]
    exact congrArg (L v u) (Matrix.sum_sum_single Z).symm
  rw [hs,hs A]
  by_cases hv : g v = g u
  · rw [ite_eq_left hv]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [blockDiagonalPart_apply]
    split
    · rfl
    · simp only [Matrix.single_zero,map_zero]
      symm
      by_contra h
      have := heightEntry_shift e σ hσ C b g hg v u i j _ h
      omega
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [blockDiagonalPart_apply]
    split
    · by_contra h
      have := heightEntry_shift e σ hσ C b g hg v u i j _ h
      omega
    · simp

include hg in
private theorem heightEntry_triangular (v u : I) (A : M)
    (hA : A.BlockTriangular (OrderDual.toDual ∘ e)) (hv : g v < g u) : L v u A = 0 := by
  have he : A = ∑ i, ∑ j, Matrix.single i j (A i j) := (Matrix.sum_sum_single A).symm
  rw [he,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_contra h
  have hs := heightEntry_shift e σ hσ C b g hg v u i j _ h
  have hl : e i < e j := by omega
  apply h
  rw [hA (show OrderDual.toDual (e j) < OrderDual.toDual (e i) from hl)]
  simp

variable (Q : VoganThetaParabolic (glReal n))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ)
local notation "τ" => translationScalarTwist (LieHom.comp (ModuleRep.lieAction (Q.restrictCoefficient C)) Q.leviToLie) α
local notation "π" => translationScalarTwist (ModuleRep.lieAction (Q.restrictCoefficient C)) (α.comp Q.projection)

/-- In a finite basis graded by integer heights, the twisted parabolic action
never decreases height and its Levi projection keeps exactly the degree-zero entries. -/
def RealDiagonalWeightHeightStatement (m : ℕ) (c : ℕ × ℕ) : Prop :=
  RealDiagonalWeightBasis σ hσ C m c →
  (∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e)) →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  ∃ (J : Type) (_ : Fintype J) (a : Module.Basis J ℂ C.Space) (r : J → ℤ),
    ∀ X : Q.lie, ∀ v u,
      (r v < r u → a.equivFun (π X (a u)) v = 0) ∧
      a.equivFun (τ (Q.projection X) (a u)) v = if r v = r u then a.equivFun (π X (a u)) v else 0

theorem realDiagonalWeightHeight (m : ℕ) (c : ℕ × ℕ) :
    RealDiagonalWeightHeightStatement e σ hσ C Q α m c := by
  classical
  rintro ⟨J,hJ,a,w,hw⟩ hQ hP
  let _ := Fintype.ofFinite J
  choose k hk using fun v => (hw v).1.1
  let r (v : J) := ∑ j, k v j * e j
  have hr (v : J) : ρ D (a v) = (r v : ℂ) • a v := by
    rw [(hw v).2]
    simp [r,hk]
  refine ⟨J, inferInstance, a, r, fun X v u => ?_⟩
  have ha (Z : (glReal n).complexLieAlgebra) :
      heightEntry σ hσ C a v u (E Z) = a.equivFun (ρ Z (a u)) v := by
    change a.equivFun (ρ ((E).symm (E Z)) (a u)) v = _
    rw [LieEquiv.symm_apply_apply]
  have hd := heightEntry_diagonal e σ hσ C a r hr v u (E X.val)
  rw [← hP,ha,ha] at hd
  change (r v < r u → a.equivFun (ρ X.val (a u) + α (Q.projection X) • a u) v = 0) ∧
    a.equivFun (ρ (Q.levi.complexInclusion (Q.projection X)) (a u) + α (Q.projection X) • a u) v =
    if r v = r u then a.equivFun (ρ X.val (a u) + α (Q.projection X) • a u) v else 0
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,hd]
  constructor
  · intro hv
    have ht := heightEntry_triangular e σ hσ C a r hr v u (E X.val) ((hQ _).mp X.property) hv
    rw [ha] at ht
    simp [ht,show u ≠ v from ne_of_apply_ne r hv.ne']
  · split
    · rfl
    · next h => simp [show u ≠ v from ne_of_apply_ne r (Ne.symm h)]

#check RealDiagonalWeightHeightStatement
end Langlands.NormalizedIntertwining.Archimedean
