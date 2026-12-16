import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentHighestInsertion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel

/-! # Extracting the leading coefficient of a tensor lift -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Finset
open scoped TensorProduct

variable {n : ℕ} {W V Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]
  {E : Fin n → Fin n → Module.End ℂ W} {F : Fin n → Fin n → Module.End ℂ V}
  {G : Fin n → Fin n → Module.End ℂ Z} {μ : Fin n → ℂ} {x : W}

/-- A functional supported at the initial grade on a lower triangular stable space. -/
def Leading (E : Fin n → Fin n → Module.End ℂ W) (U : Submodule ℂ W)
    (p : W →ₗ[ℂ] ℂ) : Prop :=
  ∀ a b, b < a → ∀ w ∈ U, E a b w ∈ U ∧ p (E a b w) = 0

theorem exists_leading (hE : MatrixAction E) (hx : Highest E μ x) (hn : x ≠ 0) :
    ∃ (U : Submodule ℂ W) (p : W →ₗ[ℂ] ℂ), x ∈ U ∧ p x ≠ 0 ∧ Leading E U p := by
  let D := ∑ i : Fin n, (i.val : ℂ) • E i i
  let c := ∑ i : Fin n, (i.val : ℂ) * μ i
  let U := ⨆ d : ℕ, D.eigenspace (c + (d : ℂ))
  let T := ⨆ d : ℕ, D.eigenspace (c + (d : ℂ) + 1)
  have hx' : x ∈ D.eigenspace c := by
    rw [Module.End.mem_eigenspace_iff]
    simp only [D,c,LinearMap.sum_apply,LinearMap.smul_apply,hx.1,smul_smul,sum_smul]
  have disj : Disjoint (D.eigenspace c) T := by
    apply (iSupIndep_def.mp D.eigenspaces_iSupIndep c).mono_right
    apply iSup_le
    intro d
    refine le_iSup_of_le (c + (d : ℂ) + 1) (le_iSup_of_le ?_ le_rfl)
    rw [add_assoc,ne_eq,add_eq_left]
    exact_mod_cast Nat.succ_ne_zero d
  have hxt : x ∉ T := fun h => hn (Submodule.disjoint_def.mp disj x hx' h)
  obtain ⟨p,hpx,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxt inferInstance
  have htu : T ≤ U := by
    apply iSup_le
    intro d
    refine le_iSup_of_le (d+1) ?_
    rw [Nat.cast_add,Nat.cast_one,add_assoc]
  have hxU : x ∈ U := by
    apply le_iSup (fun d : ℕ => D.eigenspace (c + (d : ℂ))) 0
    simpa using hx'
  refine ⟨U,p,hxU,hpx,fun a b hab w hw => ?_⟩
  have hD (v : W) : D (E a b v) = E a b (D v) + ((a.val : ℂ) - b.val) • E a b v := by
    simp only [D,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    simp_rw [hE _ _ a b v,smul_sub,smul_add,smul_ite,smul_zero]
    rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ a),
      ite_eq_left (mem_univ b),sub_smul,add_sub_assoc]
  have hmem : E a b w ∈ T := by
    refine Submodule.iSup_induction (fun d : ℕ => D.eigenspace (c + (d : ℂ)))
      (motive := fun y => E a b y ∈ T) hw ?_ (by simp) ?_
    · intro d y hy
      apply le_iSup (fun l : ℕ => D.eigenspace (c + (l : ℂ) + 1)) (d + (a.val-b.val-1))
      rw [Module.End.mem_eigenspace_iff] at hy ⊢
      rw [hD,hy,map_smul,← add_smul,Nat.cast_add,Nat.cast_sub (by omega),
        Nat.cast_sub (by omega),Nat.cast_one]
      module
    · intro y z hy hz
      rw [map_add]
      exact T.add_mem hy hz
  have he : p (E a b w) ∈ T.map p := ⟨_,hmem,rfl⟩
  rw [hp,Submodule.mem_bot] at he
  exact ⟨htu hmem,he⟩

/-- The diagonal tensor action in matrix coordinates. -/
def tensorAction (E : Fin n → Fin n → Module.End ℂ W) (F : Fin n → Fin n → Module.End ℂ V)
    (a b : Fin n) : Module.End ℂ (W ⊗[ℂ] V) :=
  (E a b).rTensor V + (F a b).lTensor W

theorem tensorAction_tmul (a b : Fin n) (w : W) (v : V) :
    tensorAction E F a b (w ⊗ₜ[ℂ] v) = E a b w ⊗ₜ[ℂ] v + w ⊗ₜ[ℂ] F a b v := by
  simp [tensorAction]

theorem MatrixAction.tensor (hE : MatrixAction E) (hF : MatrixAction F) :
    MatrixAction (tensorAction E F) := by
  intro a b i j t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx,hy]
    split_ifs <;> abel
  | tmul w v =>
    simp only [tensorAction_tmul,map_add,hE a b i j,hF a b i j]
    split_ifs <;> simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,
      TensorProduct.sub_tmul,TensorProduct.tmul_sub,TensorProduct.zero_tmul,TensorProduct.tmul_zero] <;> abel

variable {M : Fin n → V →ₗ[ℂ] Z}

theorem Insertion.tensor (hM : Insertion F G M) (E : Fin n → Fin n → Module.End ℂ W) :
    Insertion (tensorAction E F) (tensorAction E G) (fun i => (M i).lTensor W) := by
  intro a b i t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx,hy]
    split <;> abel
  | tmul w v =>
    simp only [tensorAction_tmul,LinearMap.lTensor_tmul,map_add,hM a b i]
    split <;> simp [TensorProduct.tmul_add,add_assoc]

/-- Tensors with first factor in $U$. -/
def firstIn (U : Submodule ℂ W) (V : Type) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (W ⊗[ℂ] V) := LinearMap.range (U.subtype.rTensor V)

/-- Evaluation on the first factor by the chosen leading functional. -/
def leadingMap (p : W →ₗ[ℂ] ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] : W ⊗[ℂ] V →ₗ[ℂ] V :=
  (TensorProduct.lid ℂ V).toLinearMap.comp (p.rTensor V)

variable {U : Submodule ℂ W} {p : W →ₗ[ℂ] ℂ}

theorem firstIn_tmul {x : W} (hx : x ∈ U) (v : V) : x ⊗ₜ[ℂ] v ∈ firstIn U V :=
  ⟨(⟨x,hx⟩ : U) ⊗ₜ[ℂ] v,rfl⟩

theorem leadingMap_tmul (x : W) (v : V) : leadingMap p V (x ⊗ₜ[ℂ] v) = p x • v := rfl

private theorem apply_lower (hp : Leading E U p) (F : Fin n → Fin n → Module.End ℂ V)
    (a b : Fin n) (hab : b < a) (t : W ⊗[ℂ] V) (ht : t ∈ firstIn U V) :
    tensorAction E F a b t ∈ firstIn U V ∧
    leadingMap p V (tensorAction E F a b t) = F a b (leadingMap p V t) := by
  obtain ⟨z,rfl⟩ := ht
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx.2,hy.2]
    exact ⟨Submodule.add_mem _ hx.1 hy.1,trivial⟩
  | tmul w v =>
    obtain ⟨hw,h0⟩ := hp a b hab w w.property
    rw [LinearMap.rTensor_tmul,Submodule.subtype_apply,tensorAction_tmul]
    refine ⟨Submodule.add_mem _ (firstIn_tmul hw v) (firstIn_tmul w.property _),?_⟩
    rw [map_add,leadingMap_tmul,leadingMap_tmul,leadingMap_tmul,h0,zero_smul,zero_add,map_smul]

private theorem apply_step (hp : Leading E U p) (F : Fin n → Fin n → Module.End ℂ V)
    (μ : Fin n → ℂ) (k i : Fin n) {t : W ⊗[ℂ] V} (ht : t ∈ firstIn U V) :
    step (tensorAction E F) μ k t i ∈ firstIn U V ∧
    leadingMap p V (step (tensorAction E F) μ k t i) = step F μ k (leadingMap p V t) i := by
  induction i using (measure (fun i : Fin n => n - i.val)).wf.induction with
  | h i ih =>
    by_cases hi : i < k
    · have hall (j : Fin n) (hj : j ∈ Ioi i) := by
        have hij := mem_Ioi.mp hj
        have hh := ih j (by change n - j.val < n - i.val; omega)
        have he := apply_lower hp F j i hij _ hh.1
        rw [hh.2] at he
        exact he
      rw [step_eq hi,step_eq hi,map_smul,map_sum]
      refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j hj => (hall j hj).1)),?_⟩
      congr 1
      exact sum_congr rfl fun j hj => (hall j hj).2
    · rw [step,ite_eq_right hi]
      by_cases hik : i = k
      · subst i; rw [ite_eq_left rfl,step,ite_eq_left rfl]; exact ⟨ht,rfl⟩
      · rw [ite_eq_right hik,step,ite_eq_right hik,ite_eq_right hi]; simp

private theorem apply_insertion (f : V →ₗ[ℂ] Z) (p : W →ₗ[ℂ] ℂ)
    (t : W ⊗[ℂ] V) (ht : t ∈ firstIn U V) :
    f.lTensor W t ∈ firstIn U Z ∧ leadingMap p Z (f.lTensor W t) = f (leadingMap p V t) := by
  obtain ⟨z,rfl⟩ := ht
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,hx.2,hy.2]
    exact ⟨Submodule.add_mem _ hx.1 hy.1,trivial⟩
  | tmul w v =>
    rw [LinearMap.rTensor_tmul,Submodule.subtype_apply,LinearMap.lTensor_tmul,
      leadingMap_tmul,leadingMap_tmul,map_smul]
    exact ⟨firstIn_tmul w.property _,rfl⟩

/-- A highest lift on a tensor product, keeping track of its projection to the
coefficient via the initial grade of the first factor. -/
def RealSegmentHighestCoefficient : Prop :=
  ∀ (n : ℕ) (W V Z : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] (E : Fin n → Fin n → Module.End ℂ W)
    (F : Fin n → Fin n → Module.End ℂ V) (G : Fin n → Fin n → Module.End ℂ Z)
    (M : Fin n → V →ₗ[ℂ] Z) (U : Submodule ℂ W) (p : W →ₗ[ℂ] ℂ)
    (μ : Fin n → ℂ) (k : Fin n) (t : W ⊗[ℂ] V),
    MatrixAction E → MatrixAction F → Insertion F G M → Leading E U p → t ∈ firstIn U V →
    Highest (tensorAction E F) μ t → (∀ i < k, gap μ k i ≠ 0) → (∀ i < k, gap μ k i + 1 ≠ 0) →
    (∀ i < k, M i (leadingMap p V t) = 0 ∨ ∀ l, i < l → F l i (leadingMap p V t) = 0) →
    ∃ z ∈ firstIn U Z, Highest (tensorAction E G) (fun a => μ a + if a = k then 1 else 0) z ∧
      ∃ c : ℂ, c ≠ 0 ∧ leadingMap p Z z = c • M k (leadingMap p V t)

theorem realSegmentHighestCoefficient : RealSegmentHighestCoefficient := by
  intro n W V Z _ _ _ _ _ _ E F G M U p μ k t hE hF hM hp ht hh hn hn' hx
  have he (i : Fin n) := apply_insertion (M i) p _ (apply_step hp F μ k i ht).1
  obtain ⟨c,hc,hl⟩ := realSegmentHighestInsertion n V Z F G M μ k (leadingMap p V t) hF hM hn hn' hx
  refine ⟨insertStep (tensorAction E F) (fun i => (M i).lTensor W) μ k t,
    Submodule.sum_mem _ (fun i _ => (he i).1),
    highest_insertStep (hE.tensor hF) (hM.tensor E) hh hn,c,hc,?_⟩
  rw [insertStep,map_sum,← hl,insertStep]
  exact sum_congr rfl fun i _ => (he i).2.trans (congrArg (M i) (apply_step hp F μ k i ht).2)

#check RealSegmentHighestCoefficient
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
