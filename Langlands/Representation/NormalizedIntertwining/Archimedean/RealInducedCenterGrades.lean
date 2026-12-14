import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterProjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedBlockTranslation

/-! # The projected center on the first-block grading -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
open private projected_apply upper_single from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterProjection
open private degree_preserved coefficient_split first_raises realFactorAction_bracket realFactorAction_zero from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
open private pair_derivative traceShift from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedBlockTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

section Grading
variable {V : Type} [AddCommMonoid V] [Module ℂ V] (D : Module.End ℂ V)

/-- The subspace of integral degrees at least `n`. -/
def realGradeTail (n : ℕ) : Submodule ℂ V :=
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  ⨆ j : ℕ, D.eigenspace ((j : ℂ) + n)

private theorem grade_shift (A : Module.End ℂ V) (n b : ℕ)
    (ha : ∀ x, D (A x) = A (D x) + (b : ℂ) • A x)
    {x : V} (hx : x ∈ realGradeTail D n) : A x ∈ realGradeTail D (n+b) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  refine Submodule.iSup_induction (fun j : ℕ => D.eigenspace ((j : ℂ) + n))
    (motive := fun y => A y ∈ realGradeTail D (n+b)) hx ?_ (by simp) ?_
  · intro j y hy
    apply (le_iSup (fun k : ℕ => D.eigenspace ((k : ℂ) + ↑(n+b))) j)
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [ha, hy, map_smul, ← add_smul, Nat.cast_add, add_assoc]
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

set_option maxHeartbeats 250000 in
private theorem grade_projection (n : ℕ) : ∃ p : Module.End ℂ V,
    (∀ y ∈ realGradeTail D n, D (p y) = (n : ℂ) • p y ∧ y + (-1 : ℂ) • p y ∈ realGradeTail D (n+1)) ∧
    (∀ y ∈ realGradeTail D (n+1), p y = 0) ∧
    (∀ A : Module.End ℂ V, (∀ y, D (A y) = A (D y)) → ∀ y ∈ realGradeTail D n,
      p (A y) = A (p y)) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let U := D.eigenspace (n : ℂ)
  let T := realGradeTail D (n+1)
  have hd : Disjoint U T := by
    apply (iSupIndep_def.mp D.eigenspaces_iSupIndep (n : ℂ)).mono_right
    change (⨆ j : ℕ, D.eigenspace ((j : ℂ) + ↑(n+1 : ℕ))) ≤ _
    apply iSup_le
    intro j
    apply le_iSup_of_le ((j : ℂ) + ↑(n+1 : ℕ))
    apply le_iSup_of_le _
    · exact le_rfl
    exact_mod_cast (show j + (n+1) ≠ n by omega)
  have hs : realGradeTail D n = U ⊔ T := by
    unfold realGradeTail
    rw [← sup_iSup_nat_succ]
    simp only [U,T,realGradeTail,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : ℂ) (n : ℂ)]
  have hker : LinearMap.ker (T.mkQ.comp U.subtype) = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => ?_
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
    exact (Subtype.ext (Submodule.disjoint_def.mp hd _ y.property hy))
  obtain ⟨r,hr⟩ := (T.mkQ.comp U.subtype).exists_leftInverse_of_injective hker
  let p := U.subtype.comp (r.comp T.mkQ)
  have ht (y : V) (hy : y ∈ T) : p y = 0 := by
    simp only [p,LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero T).mpr hy,map_zero]
  have hu (y : V) (hy : y ∈ U) : p y = y :=
    congrArg U.subtype (DFunLike.congr_fun hr (⟨y,hy⟩ : U))
  have h (y : V) (hy : y ∈ realGradeTail D n) : D (p y) = (n : ℂ) • p y ∧ y - p y ∈ T := by
    rw [hs] at hy
    obtain ⟨u,hu',t,ht',rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,hu _ hu',ht _ ht',add_zero,add_sub_cancel_left]
    exact ⟨Module.End.mem_eigenspace_iff.mp hu',ht'⟩
  refine ⟨p,fun y hy => by simpa [sub_eq_add_neg] using h y hy,ht,?_⟩
  intro A hA y hy
  have ha : A (p y) ∈ U := by rw [Module.End.mem_eigenspace_iff,hA,(h y hy).1,map_smul]
  have hb := ht _ (grade_shift D A (n+1) 0 (fun v => by simp [hA]) (h y hy).2)
  rw [map_sub,map_sub,hu _ ha,sub_eq_zero] at hb
  exact hb
end Grading

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (F : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ
local notation "E" => (kFiniteLeviProduct π : Type) ⊗[ℂ] F.Space
local notation "D" => realFactorAction π F (realFirstProjector B)
local notation "L" => realTensorCoefficientDerivative π s F
local notation "H" => realGradeTail D

private theorem derivative_zero (hB : B.length = 2) (x : E) : L 0 x = 0 := by
  let p : Fin B.length := ⟨0,by omega⟩
  let q : Fin B.length := ⟨1,by omega⟩
  have hne : p ≠ q := by simp [p,q]
  have hall (j : Fin B.length) : j = p ∨ j = q := by unfold p q; omega
  have hz : realLeviDerivative π s 0 = 0 := by
    ext v : 1
    apply (realLeviPairEquiv π hne hall).injective
    rw [pair_derivative]
    have he (j : Fin B.length) : diagBlock B (0 : Mat) j = 0 := by ext; rfl
    simp [traceShift,he,leviTensorSum]
  change LinearMap.rTensor F.Space (realLeviDerivative π s 0) x + realFactorAction π F 0 x = 0
  simp [hz,realFactorAction_zero]

private theorem upper_shift (hB : B.length = 2) (n : ℕ) {i j : Fin N}
    (h : blockIndex B i < blockIndex B j) (x : E) (hx : x ∈ H n) :
    L (Matrix.single i j 1) x ∈ H (n+1) := by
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
  change L a x ∈ _
  rw [coefficient_split,he,derivative_zero π s F hB,zero_add,sub_zero]
  apply grade_shift D (realFactorAction π F a) n 1 _ hx
  intro y
  have hr := first_raises B hB (upper_single B h.le)
  change ⁅realFirstProjector B, a - realDiagonalPart B a⁆ = a - realDiagonalPart B a at hr
  rw [he,sub_zero] at hr
  rw [realFactorAction_bracket,hr,Nat.cast_one,one_smul]

private theorem diagonal_commutes (j : Fin B.length) (a b : Fin (B.size j)) (x : E) :
    D (L (Matrix.single (B.index j a) (B.index j b) 1) x) =
    L (Matrix.single (B.index j a) (B.index j b) 1) (D x) := by
  let u : Mat := Matrix.single (B.index j a) (B.index j b) 1
  have he : realDiagonalPart B u = u := by
    ext k l
    by_cases hk : B.index j a = k
    · subst k
      by_cases hl : B.index j b = l
      · subst l; simp [realDiagonalPart,coordinateBlock_index]
      · simp [realDiagonalPart,u,hl]
    · simp [realDiagonalPart,u,hk]
  simpa only [he] using degree_preserved π s F u x

variable (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W)
  (g : (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space) →ₗ[ℂ] W)

/-- The diagonal differential, including the normalization of induction,
is represented by `ρ` through the linear map `g`. -/
def RealInducedDiagonalAction : Prop :=
  ∀ a : Coord (blockRanks B Unit), ∀ y : (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space),
    g (realTensorCoefficientDerivative π s F (Matrix.single (blockCoord B a).2.1 (blockCoord B a).2.2 1) y) =
      ρ (glBasis ℂ (blockRanks B Unit) a) (g y)

private theorem lower_layer (hB : B.length = 2) (hg : Function.Injective g)
    (ha : RealInducedDiagonalAction π s F ρ g) (n : ℕ) (T : Submodule ℂ E)
    (ht : H (n+1) ≤ T) (z : (glReal N).envelopingCenter) (hz : χ z = 1)
    (hk : ∀ y, D y = (n : ℂ) • y → lift ℂ ρ (realInducedCenterProjection B z).val (g y) ∈ T.map g) :
    RealInducedCenterLowers π s F χ (H n) T := by
  obtain ⟨p,hp,htp,hc⟩ := grade_projection D n
  refine ⟨z,hz,?_⟩
  intro X f hf hS x
  have he : g (p (f (lift ℂ X.lieAction z.val x))) =
      lift ℂ ρ (realInducedCenterProjection B z).val (g (p (f x))) := by
    refine projected_apply B X ρ (g.comp (p.comp f)) ?_ ?_ z x
    · intro i j hij v
      simp only [LinearMap.comp_apply,hf _ (upper_single B hij.le),
        htp _ (upper_shift π s F hB n hij _ (hS v)),map_zero]
    · rintro ⟨⟨⟨⟩,j⟩,a,b⟩ v
      have hj : blockIndex B (B.index j a) ≤ blockIndex B (B.index j b) := by simp
      change g (p (f (X.lieAction (realBlockDirection (Matrix.single (B.index j a) (B.index j b) 1)) v))) = _
      rw [hf _ (upper_single B hj),hc _ (diagonal_commutes π s F j a b) _ (hS v)]
      exact ha ⟨((),j),a,b⟩ _
  have hm := hk _ (hp _ (hS x)).1
  rw [← he] at hm
  obtain ⟨v,hv,heq⟩ := hm
  have hy := ht (hp _ (hS (lift ℂ X.lieAction z.val x))).2
  rw [hg heq] at hv
  have ht' := T.add_mem hy hv
  let : AddCommGroup (E) := Module.addCommMonoidToAddCommGroup ℂ
  simpa only [neg_one_smul,add_assoc,neg_add_cancel,add_zero] using ht'

/-- A bounded nonnegative grading permits separate central operators on
its layers. At degree zero we retain the subspace `U`. -/
def RealInducedCenterGradesStatement (U : Submodule ℂ E) : Prop :=
  B.length = 2 → Function.Injective g → RealInducedDiagonalAction π s F ρ g →
  H 0 = ⊤ → (∃ m : ℕ, H (m+1) = ⊥) →
  (∃ z : (glReal N).envelopingCenter, χ z = 1 ∧ ∀ y, D y = 0 →
    lift ℂ ρ (realInducedCenterProjection B z).val (g y) ∈ U.map g) →
  (∀ n : ℕ, ∃ z : (glReal N).envelopingCenter, χ z = 1 ∧
    ∀ y, D y = ((n : ℂ) + 1) • y → lift ℂ ρ (realInducedCenterProjection B z).val (g y) = 0) →
  RealInducedCenterLowers π s F χ ⊤ (U ⊔ realPositiveGrades D) ∧
  RealInducedCenterLowers π s F χ (realPositiveGrades D) ⊥

#check RealInducedCenterGradesStatement

theorem realInducedCenterGrades (U : Submodule ℂ E) :
    RealInducedCenterGradesStatement π s F χ ρ g U := by
  rintro hB hg ha h0 ⟨m,hm⟩ ⟨z,hz,hk⟩ hpos
  have h1 : H 1 = realPositiveGrades D := by
    unfold realGradeTail realPositiveGrades ModuleRep.positiveGradeSpace
    simp only [Nat.cast_one]
  constructor
  · rw [← h0]
    refine lower_layer π s F χ ρ g hB hg ha 0 _ (by rw [zero_add,h1]; exact le_sup_right) z hz ?_
    intro y hy
    rw [Nat.cast_zero,zero_smul] at hy
    exact Submodule.map_mono le_sup_left (hk y hy)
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
      obtain ⟨w,hw,hw'⟩ := hpos m
      refine RealInducedCenterLowers.trans ih (lower_layer π s F χ ρ g hB hg ha (m+1) _ le_rfl w hw ?_)
      intro y hy
      rw [Nat.cast_add,Nat.cast_one] at hy
      rw [hw' _ hy]
      exact Submodule.zero_mem _

end Langlands.NormalizedIntertwining.Archimedean
