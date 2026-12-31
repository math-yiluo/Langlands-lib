import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearSL2

/-! # The inner flag of a merged pair of coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2

open Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis Langlands.RealReductive
  Langlands.Shimura Langlands.LinearLieGroup SmoothModel RootFourier SelfDualBlocks
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open scoped _root_.Matrix

variable {n : ℕ} {K : Type} [RCLike K] {i j : Fin n}

/-- Identify just `i,j` in the outer flag. -/
def merge (i j a : Fin n) : ℤ := if a = j then i.val else a.val

/-- Order the two distinguished lines inside the block. -/
def order (i j a : Fin n) : ℤ := if a = i then -1 else if a = j then 1 else 0

theorem merge_eq (i j : Fin n) : merge i j i = merge i j j := by simp [merge]

theorem merge_cases {a b : Fin n} (e : merge i j a = merge i j b) :
    a = b ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
  unfold merge at e
  split_ifs at e <;> omega

variable (h : i ≠ j)

include h in
theorem order_lt : order i j i < order i j j := by simp [order,h.symm]

include h in
theorem ordered {a b : Fin n} (e : merge i j a = merge i j b)
    (l : order i j a < order i j b) : a = i ∧ b = j := by
  rcases merge_cases e with rfl | hab | ⟨rfl,rfl⟩
  · exact (lt_irrefl _ l).elim
  · exact hab
  · exact (not_lt_of_ge (order_lt h).le l).elim

include h in
theorem merged_lt (hij : i.val + 1 = j.val) (a b : Fin n) : a < b ↔
    merge i j a < merge i j b ∨ merge i j a = merge i j b ∧ order i j a < order i j b := by
  have e : a < b ↔ merge i j a < merge i j b ∨ a = i ∧ b = j := by
    unfold merge
    split_ifs <;> omega
  rw [e]
  apply or_congr_right
  exact ⟨by rintro ⟨rfl,rfl⟩; exact ⟨merge_eq _ _,order_lt h⟩,fun t => ordered h t.1 t.2⟩

/-- The infinitesimal diagonal torus of the two-coordinate copy. -/
def axis (K : Type) [RCLike K] (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun a => algebraMap ℝ K (-(order i j a : ℝ))

theorem axis_star (i j : Fin n) : (axis K i j)ᴴ = axis K i j := by
  ext a b
  by_cases e : a = b <;> simp [axis,e,Ne.symm,RCLike.algebraMap_eq_ofReal]

theorem exp_axis (t : ℝ) :
    (embed h (sl2Diag (splitScale K t))).val = NormedSpace.exp (t • axis K i j) := by
  rw [embed_diag]
  have he : t • axis K i j =
      Matrix.diagonal (fun a => algebraMap ℝ K (t * -(order i j a : ℝ))) := by
    ext a b
    by_cases e : a = b <;> simp [axis,e,RCLike.real_smul_eq_coe_mul,RCLike.algebraMap_eq_ofReal]
  rw [he,Matrix.exp_diagonal]
  congr 1
  funext a
  rw [Pi.coe_exp,← NormedSpace.map_exp (algebraMap ℝ K) (continuous_algebraMap ℝ K),← Real.exp_eq_exp_ℝ]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [order,hai,haj,h.symm,splitScale,Real.exp_neg,RCLike.algebraMap_eq_ofReal]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)

/-- The upper flag of the special linear copy in the outer zero Levi. -/
def innerFlag (h : i ≠ j) (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _)
    (hd : R.dagger = AlgebraInvolution.ofStar) : FlagPair P.pair.zeroLevi (order i j) where
  pair := Grading.pair {
    elem := axis K i j
    lie := by
      rw [RealReductiveGroup.mem_lieAlgebra]
      intro t
      refine ⟨inside h P hu (merge_eq i j) (sl2Diag (splitScale K t)),?_⟩
      rw [P.pair.zeroLevi_toUnits_apply,hu,MonoidHom.id_apply,coe_inside,exp_axis]
    fixed := by
      rw [P.pair.zeroLevi_dagger,hd]
      exact axis_star i j }
  regular := rfl

variable (Q : FlagPair P.pair.zeroLevi (order i j))

include hd in
theorem compact (g : SL2.G K) (hg : g.valᴴ * g.val = 1) : inside h P hu (merge_eq i j) g ∈ P.pair.zeroLevi.maximalCompact := by
  rw [P.pair.zeroLevi.mem_maximalCompact_iff_dagger_mul_self,P.pair.zeroLevi_dagger,hd,
    P.pair.zeroLevi_toUnits_apply,hu,MonoidHom.id_apply,coe_inside]
  exact embed_unitary h g hg

theorem diagonal (t : ℝ) : inside h P hu (merge_eq i j) (sl2Diag (splitScale K t)) = Q.pair.splitPartExp (t • Q.pair.regularElement) := by
  apply P.pair.zeroLevi.isEmbedding.injective
  apply Units.ext
  rw [Q.pair.coe_splitPartExp,P.pair.zeroLevi.coe_toUnits_exp,P.pair.zeroLevi_toUnits_apply,
    hu,MonoidHom.id_apply,coe_inside,exp_axis]
  change NormedSpace.exp (t • axis K i j) = NormedSpace.exp (t • Q.pair.regular)
  rw [Q.regular]
  rfl

theorem upper (x : K) : inside h P hu (merge_eq i j) (sl2Upper x) ∈ Q.pair.nilradicalSubgroup := by
  rw [Q.mem_nilradicalSubgroup_iff,P.pair.zeroLevi_toUnits_apply,hu,MonoidHom.id_apply,coe_inside,embed_upper]
  constructor
  · intro a b e
    have hn : a ≠ b := by rintro rfl; exact lt_irrefl _ e
    have ho : ¬ (i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact (order_lt h).not_gt e
    simp [hn,ho]
  · intro a b e
    have ho : ¬ (i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact (order_lt h).ne e
    simp [ho]

include h in
theorem radical_matrix (g : Q.pair.nilradicalSubgroup) :
    let A := (P.pair.zeroLevi.toUnits g).val
    A = 1 + Matrix.single i j (A i j) := by
  obtain ⟨u,d⟩ := (Q.mem_nilradicalSubgroup_iff _).mp g.property
  have hb : IsBlockDiagonal (merge i j) (P.pair.zeroLevi.toUnits g).val :=
    P.block_of_mem_levi g.val.property.1
  dsimp only
  ext a b
  rw [Matrix.add_apply,Matrix.single_apply]
  split
  · next e => rw [← e.1,← e.2,Matrix.one_apply_ne h,zero_add]
  · next e =>
    rw [add_zero]
    rcases lt_trichotomy (order i j a) (order i j b) with ht | ht | ht
    · have ne : merge i j a ≠ merge i j b := fun he => e ⟨(ordered h he ht).1.symm,(ordered h he ht).2.symm⟩
      rw [hb a b ne,Matrix.one_apply_ne (fun he => ne (congrArg _ he))]
    · exact d _ _ ht
    · rw [u _ _ ht,Matrix.one_apply_ne (fun he => ht.ne (congrArg _ he.symm))]

/-- A single root coordinate on the full unipotent radical of the inner flag. -/
def coord (h : i ≠ j) (P : FlagPair R (merge i j)) (hu : R.toUnits = MonoidHom.id _)
    (Q : FlagPair P.pair.zeroLevi (order i j)) : K ≃ₜ Q.pair.nilradicalSubgroup where
  toFun x := ⟨inside h P hu (merge_eq i j) (sl2Upper x),upper h P hu Q x⟩
  invFun g := (P.pair.zeroLevi.toUnits g).val i j
  left_inv x := by
    simp only [P.pair.zeroLevi_toUnits_apply,hu,MonoidHom.id_apply,coe_inside,embed_upper]
    simp [h]
  right_inv g := by
    apply Subtype.ext
    apply P.pair.zeroLevi.isEmbedding.injective
    apply Units.ext
    refine Eq.trans ?_ (radical_matrix h P Q g).symm
    rw [P.pair.zeroLevi_toUnits_apply,hu,MonoidHom.id_apply,coe_inside,embed_upper]
  continuous_toFun := ((inside h P hu (merge_eq i j)).continuous.comp SL2.continuous_sl2Upper).subtype_mk _
  continuous_invFun := (Units.continuous_val.comp
    (P.pair.zeroLevi.isEmbedding.continuous.comp continuous_subtype_val)).matrix_elem i j

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2
