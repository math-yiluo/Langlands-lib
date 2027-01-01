import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionMultiplier
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLDirections
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearSL2

/-! # One matrix entry on each ray of a complete linear flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SelfDualBlocks
  Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis RootFourier
  SmoothModel Module LinearSL2

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {n : ℕ} {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)
  (T : LinearDirections P.pair n) {i j k l : Fin n}

/-- Oriented ray of the matrix coordinate `(i,j)`. -/
def entryRay (i j : Fin n) : Dual ℝ P.pair.splitPart :=
  P.pair.rootRay (P.entryWeight i j)

theorem entryRay_swap (i j : Fin n) : P.entryRay j i = -P.entryRay i j := by
  have he : P.entryWeight j i = -P.entryWeight i j := by
    ext X
    simp only [entryWeight_apply,LinearMap.neg_apply,map_sub]
    abel
  simp [entryRay,he,ParabolicPair.rootRay]

variable (hT : ∀ i j, T.ray i j = P.entryRay i j)

include hT in
theorem entryRay_injective (h : i ≠ j) (h' : k ≠ l)
    (he : P.entryRay i j = P.entryRay k l) : i = k ∧ j = l := by
  have e : i < j ↔ k < l := by
    have e₁ := T.positive 1 _ _ h
    rw [hT,he,← hT,T.positive _ _ _ h'] at e₁
    exact e₁.symm
  rcases lt_or_gt_of_ne h with h₁|h₁
  · exact T.positive_ray_injective h₁ (e.mp h₁) (by rw [hT,hT,he])
  · have h₂ := lt_of_le_of_ne (not_lt.mp (mt e.mpr h₁.not_gt)) h'.symm
    exact (T.positive_ray_injective h₁ h₂ (by
      rw [hT,hT,P.entryRay_swap i j,P.entryRay_swap k l,he])).symm

include hU hd hT

theorem entry_rayRoots (h : i ≠ j) :
    P.pair.rayRoots (P.entryRay i j) = {P.entryWeight i j} := by
  classical
  ext β
  rw [P.pair.mem_rayRoots,Finset.mem_singleton]
  constructor
  · rintro ⟨hβ,he⟩
    obtain ⟨k,l,hkl,rfl⟩ := P.root_eq_entryWeight hd hβ
    obtain ⟨rfl,rfl⟩ := P.entryRay_injective T hT hkl h he
    rfl
  · rintro rfl
    exact ⟨P.entryWeight_root hd (ArchimedeanGLFactor.mem_glLie R hU) h,rfl⟩

theorem entry_raySpace (h : i ≠ j) :
    P.pair.raySpace (P.entryRay i j) = P.pair.rootSpace (P.entryWeight i j) := by
  classical
  simp [ParabolicPair.raySpace,P.entry_rayRoots hU hd T hT h]

theorem mem_entry_raySpace (h : i ≠ j) (X : Matrix (Fin n) (Fin n) K) :
    X ∈ P.pair.raySpace (P.entryRay i j) ↔ X = Matrix.single i j (X i j) := by
  rw [P.entry_raySpace hU hd T hT h]
  constructor
  · intro hX
    ext k l
    by_cases hk : X k l = 0
    · by_cases a : i = k
      · subst k
        by_cases b : j = l
        · subst l
          simp
        · simp [hk,b]
      · simp [hk,a]
    have he : P.entryWeight k l = P.entryWeight i j := by
      ext H
      have e := congrArg (fun Z : Matrix (Fin n) (Fin n) K => Z k l)
        ((P.pair.mem_rootSpace.mp hX).2 H)
      rw [P.commutator_entry hd,Matrix.smul_apply] at e
      exact smul_left_injective ℝ hk e
    have hkl : k ≠ l := by
      rintro rfl
      apply (P.entryWeight_root hd (ArchimedeanGLFactor.mem_glLie R hU) h).1
      rw [← he]
      ext H
      simp [entryWeight_apply]
    obtain ⟨rfl,rfl⟩ := P.entryRay_injective T hT hkl h (by rw [entryRay,entryRay,he])
    simp
  · intro he
    exact he.symm ▸ P.single_rootSpace hd (ArchimedeanGLFactor.mem_glLie R hU) i j (X i j)

/-- The ray has the real vector space structure of one copy of the field. -/
def entryEquiv (hU : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (T : LinearDirections P.pair n) (hT : ∀ i j, T.ray i j = P.entryRay i j) (h : i ≠ j) :
    P.pair.raySpace (P.entryRay i j) ≃ₗ[ℝ] K where
  toFun X := X.val i j
  invFun x := ⟨Matrix.single i j x,(P.mem_entry_raySpace hU hd T hT h _).mpr (by simp)⟩
  left_inv X := Subtype.ext ((P.mem_entry_raySpace hU hd T hT h _).mp X.property).symm
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_raySum (h : i ≠ j) :
    P.pair.raySum (P.entryRay i j) = (finrank ℝ K : ℝ) • P.entryWeight i j := by
  classical
  have he := (P.entryEquiv hU hd T hT h).finrank_eq
  rw [P.entry_raySpace hU hd T hT h] at he
  rw [ParabolicPair.raySum,P.entry_rayRoots hU hd T hT h,Finset.sum_singleton,he]

theorem mem_entry_rayExp (h : i ≠ j) (g : GeneralLinear n K) :
    g ∈ P.pair.rayExp (P.entryRay i j) ↔ ∃ x : K, g.val = 1 + Matrix.single i j x := by
  constructor
  · rintro ⟨X,hX,rfl⟩
    refine ⟨X.val i j,?_⟩
    have he := R.coe_toUnits_exp X
    rw [hU,MonoidHom.id_apply] at he
    exact he.trans ((congrArg NormedSpace.exp ((P.mem_entry_raySpace hU hd T hT h _).mp hX)).trans
      (exp_single h _))
  · rintro ⟨x,hx⟩
    let X : R.lieAlgebra := ⟨Matrix.single i j x,ArchimedeanGLFactor.mem_glLie R hU _⟩
    refine ⟨X,(P.mem_entry_raySpace hU hd T hT h _).mpr (by simp [X]),Units.ext ?_⟩
    have he := R.coe_toUnits_exp X
    rw [hU,MonoidHom.id_apply] at he
    exact he.trans ((exp_single h x).trans hx.symm)

theorem entry_images (h : i ≠ j) :
    RootImages (embed (K := K) h).toMonoidHom (P.pair.rayExp (P.entryRay i j))
      (P.pair.rayExp (-P.entryRay i j)) := by
  constructor
  · change Topology.IsEmbedding fun x => embed h (sl2Upper (x : K))
    have hc : Continuous (fun g : GeneralLinear n K => g.val i j) :=
      (Units.continuous_val).matrix_elem i j
    apply Topology.IsEmbedding.of_comp ((embed h).continuous.comp SL2.continuous_sl2Upper) hc
    convert Topology.IsEmbedding.id (X := K) using 1
    funext x
    simp [Function.comp,embed_upper,h]
  · ext g
    rw [P.mem_entry_rayExp hU hd T hT h]
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x,embed_upper h x⟩,
      fun ⟨x,hx⟩ => ⟨x,Units.ext ((embed_upper h x).trans hx.symm)⟩⟩
  · rw [← P.entryRay_swap]
    ext g
    rw [P.mem_entry_rayExp hU hd T hT h.symm]
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x,embed_lower h x⟩,
      fun ⟨x,hx⟩ => ⟨x,Units.ext ((embed_lower h x).trans hx.symm)⟩⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
