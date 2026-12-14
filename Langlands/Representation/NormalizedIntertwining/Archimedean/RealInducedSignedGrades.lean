import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterGrades
import Langlands.Representation.RealReductive.KTypeDifferential

/-! # Central lowering for a bounded integral grading -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
open private grade_projection grade_shift diagonal_commutes derivative_zero lower_layer from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterGrades
open private upper_single from Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterProjection
open private coefficient_split first_raises realFactorAction_bracket from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
attribute [local instance 100] LieRing.ofAssociativeRing

section Shift
variable {V : Type} [AddCommMonoid V] [Module ℂ V] (D : Module.End ℂ V)

/-- The subspace of integral degrees at least `-n`. -/
def realNegativeTail (n : ℕ) : Submodule ℂ V :=
  realGradeTail (D + (n : ℂ) • LinearMap.id) 0

private theorem tail_step (n : ℕ) :
    realGradeTail (D + ((n : ℂ) + 1) • LinearMap.id) 1 = realNegativeTail D n := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  unfold realNegativeTail realGradeTail
  apply iSup_congr
  intro j
  ext y
  simp only [Module.End.mem_eigenspace_iff,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Nat.cast_zero,add_zero,Nat.cast_one,add_smul,one_smul,← add_assoc,add_left_inj]

private theorem shift_commutes (A : Module.End ℂ V) (t b : ℂ)
    (ha : ∀ y, D (A y) = A (D y) + b • A y) (x : V) :
    (D + t • LinearMap.id : Module.End ℂ V) (A x) = A ((D + t • LinearMap.id : Module.End ℂ V) x) + b • A x := by
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,ha,map_add,map_smul,add_right_comm]
end Shift

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W)
  (g : (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) →ₗ[ℂ] W)
local notation "E" => (kFiniteLeviProduct π : Type) ⊗[ℂ] F.Space
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "L" => realTensorCoefficientDerivative π s F
local notation "H" => realGradeTail D
local notation "J" => realNegativeTail D
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

private theorem strict_upper (hB : B.length = 2) {i j : Fin N}
    (h : blockIndex B i < blockIndex B j) (x : E) :
    D (L (Matrix.single i j 1) x) = L (Matrix.single i j 1) (D x) + L (Matrix.single i j 1) x := by
  let a : Mat := Matrix.single i j 1
  have he : realDiagonalPart B a = 0 := by
    ext k l
    have hne : B.coordinateBlock i ≠ B.coordinateBlock j := h.ne
    by_cases hk : i = k
    · subst k
      by_cases hl : j = l
      · subst l; simp [realDiagonalPart,hne]
      · simp [realDiagonalPart,a,hl]
    · simp [realDiagonalPart,a,hk]
  have hr := first_raises B hB (upper_single B h.le)
  change ⁅realFirstProjector B, a - realDiagonalPart B a⁆ = a - realDiagonalPart B a at hr
  rw [he,sub_zero] at hr
  have hL (y : E) : L a y = realFactorAction π F a y := by
    rw [coefficient_split,he,derivative_zero π s F hB,zero_add,sub_zero]
  change D (L a x) = L a (D x) + L a x
  rw [hL,hL,realFactorAction_bracket,hr]

private theorem negative_step (hB : B.length = 2) (hg : Function.Injective g)
    (ha : RealInducedDiagonalAction π s F ρ g) (n : ℕ)
    (hk : ∃ z : (glReal N).envelopingCenter, χ z = 1 ∧ ∀ y, D y = -((n : ℂ) + 1) • y →
        lift ℂ ρ (realInducedCenterProjection B z).val (g y) = 0) :
    RealInducedCenterLowers π s F χ (J (n+1)) (J n) := by
  let A : Module.End ℂ (E) := D + ((n : ℂ) + 1) • LinearMap.id
  have h0 : J (n+1) = realGradeTail A 0 := by simp only [realNegativeTail,A,Nat.cast_add,Nat.cast_one]
  have h1 : realGradeTail A 1 = J n := tail_step D n
  rw [h0,←h1]
  obtain ⟨p,hp,ht,hc⟩ := grade_projection A 0
  refine realInducedCenterProjection_lower B π s F χ _ _ ρ (g.comp p) ?_ ?_ ?_ ?_
  · intro y hy he
    have he' : p y = 0 := hg (he.trans (map_zero g).symm)
    simpa only [he',smul_zero,add_zero] using (hp y hy).2
  · intro i j hij y hy
    rw [LinearMap.comp_apply,ht _ (grade_shift A _ 0 1 ?_ hy),map_zero]
    exact shift_commutes D _ _ _ (by intro x; rw [Nat.cast_one,one_smul,strict_upper π s F hB hij])
  · rintro ⟨⟨⟨⟩,j⟩,a,b⟩ y hy
    let u : Mat := Matrix.single (B.index j a) (B.index j b) 1
    have he (v : E) : A (L u v) = L u (A v) := by
      simp only [A,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,u,
        diagonal_commutes π s F j a b]
    change g (p (L u y)) = _
    rw [hc _ he y hy]
    exact ha ⟨((),j),a,b⟩ _
  · obtain ⟨z,hz,hk⟩ := hk
    refine ⟨z,hz,?_⟩
    intro y hy
    apply hk
    let : AddCommGroup (E) := Module.addCommMonoidToAddCommGroup ℂ
    have h := (hp y hy).1
    simp only [A,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,Nat.cast_zero,zero_smul] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h

private theorem kill_other (hg : Function.Injective g)
    (ha : RealInducedDiagonalAction π s F ρ g) (U : Submodule ℂ E) (hd : ∀ y ∈ U, D y = 0)
    (z : (glReal N).envelopingCenter)
    (hz : ∀ y, lift ℂ ρ (realInducedCenterProjection B z).val (g y) ∈ U.map g)
    (t : ℂ) (ht : t ≠ 0) (y : E) (hy : D y = t • y) :
    lift ℂ ρ (realInducedCenterProjection B z).val (g y) = 0 := by
  let : AddCommGroup (E) := Module.addCommMonoidToAddCommGroup ℂ
  let S := (D).eigenspace t
  have hs : ∀ X, ∀ w ∈ S.map g, ρ X w ∈ S.map g := by
    rintro X _ ⟨v,hv,rfl⟩
    let b := glBasis ℂ (blockRanks B Unit)
    rw [← b.sum_repr X,map_sum,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul,LinearMap.smul_apply]
    apply Submodule.smul_mem
    change ρ (glBasis ℂ (blockRanks B Unit) a) (g v) ∈ _
    rw [← ha a]
    apply Submodule.mem_map_of_mem
    obtain ⟨⟨⟨⟩,j⟩,p,q⟩ := a
    change L (Matrix.single (B.index j p) (B.index j q) 1) v ∈ S
    rw [Module.End.mem_eigenspace_iff,diagonal_commutes,Module.End.mem_eigenspace_iff.mp hv,map_smul]
  have he := lift_apply_mem ρ (S.map g) hs (realInducedCenterProjection B z).val
    (Submodule.mem_map_of_mem (show y ∈ S from Module.End.mem_eigenspace_iff.mpr hy))
  obtain ⟨u,hu,hu'⟩ := hz y
  obtain ⟨v,hv,hv'⟩ := he
  have heq := hg (hv'.trans hu'.symm)
  subst v
  have hz' := Module.End.mem_eigenspace_iff.mp hv
  rw [hd u hu] at hz'
  rw [← hu',(smul_eq_zero.mp hz'.symm).resolve_left ht,map_zero]

variable (π' : Blocks ℝ B) (s' : Fin B.length → ℂ)
  (i : kFiniteLeviProduct π' →ₗ[ℂ] ↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)

/-- A projected operator with image in a compact Levi copy of degree zero
bounds the compact multiplicities of the central part of the tensor. -/
def RealInducedSignedGradesStatement [FiniteDimensional ℂ F.Space] : Prop :=
  B.length = 2 → Function.Injective g → RealInducedDiagonalAction π s F ρ g →
  (∃ n : ℕ, J n = ⊤) → (∃ m : ℕ, H (m+1) = ⊥) →
  Function.Injective i → (∀ y, D (i y) = 0) →
  (∀ q y, i (compactLeviProductRep π' q y) = realLeviTensorAction π F q (i y)) →
  (∃ z : (glReal N).envelopingCenter, χ z = 1 ∧ ∀ y,
    lift ℂ ρ (realInducedCenterProjection B z).val (g y) ∈ (LinearMap.range i).map g) →
  RealSegmentCompactBound χ (realInducedTensorModule π s F) (realInducedPairModule π' s')

#check RealInducedSignedGradesStatement

theorem realInducedSignedGrades [FiniteDimensional ℂ F.Space] :
    RealInducedSignedGradesStatement π s F χ ρ g π' s' i := by
  rintro hB hg ha ⟨n,hn⟩ ⟨m,hm⟩ hi hd hK ⟨z,hz,hz'⟩
  have he := kill_other π s F ρ g hg ha (LinearMap.range i) (by rintro _ ⟨v,rfl⟩; exact hd v) z hz'
  have h1 : H 1 = realPositiveGrades D := by
    unfold realGradeTail realPositiveGrades ModuleRep.positiveGradeSpace
    simp only [Nat.cast_one]
  apply realInducedCenterLowering π s F π' s' i χ hB hi hd hK
  · rw [← hn]
    clear hn
    induction n with
    | zero =>
      have h0 : J 0 = H 0 := by simp [realNegativeTail]
      rw [h0]
      refine lower_layer π s F χ ρ g hB hg ha 0 _ (by rw [zero_add,h1]; exact le_sup_right) z hz ?_
      exact fun y _ => Submodule.map_mono le_sup_left (hz' y)
    | succ n ih =>
      refine (negative_step π s F χ ρ g hB hg ha n ⟨z,hz,he _ ?_⟩).trans ih
      exact neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
  · rw [← h1,← hm]
    clear hm
    induction m with
    | zero =>
      refine ⟨1,map_one χ,?_⟩
      intro X f _ hS x
      change f (lift ℂ X.lieAction 1 x) ∈ H 1
      rw [map_one]
      exact hS x
    | succ m ih =>
      refine ih.trans (lower_layer π s F χ ρ g hB hg ha (m+1) _ le_rfl z hz ?_)
      intro y hy
      rw [he _ (by exact_mod_cast Nat.succ_ne_zero m) y hy]
      exact Submodule.zero_mem _

end Langlands.NormalizedIntertwining.Archimedean
