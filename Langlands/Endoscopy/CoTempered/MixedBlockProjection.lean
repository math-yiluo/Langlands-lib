import Langlands.Endoscopy.CoTempered.MixedBlockDecomposition
import Langlands.Endoscopy.CoTempered.MixedLabelPlane

/-! # Projections of tempered Artin parameters onto special blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure _root_.Matrix
universe u t
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

/-- On a tempered A-parameter the associated representation forgets the Arthur factor. -/
theorem tempered_eval {A : ARep nonarchimedean (weilSubgroup F E) n} (hA : TemperedA A)
    (w : weilSubgroup F E) (b a : SL₂) :
    A.val ((w,b),a) = (associatedArtinRep A).val (w,b) := by
  have h (c : SL₂) : A.val ((w,b),c) = A.val ((w,b),1) := by
    rw [show ((w,b),c) = ((w,b),1) * (1,c) by simp, map_mul, hA, mul_one]
  exact (h a).trans (h ((artinNorm F E).diagonal w)).symm

namespace BlockDecomposition
variable {φ : LRep nonarchimedean (weilSubgroup F E) n} (B : BlockDecomposition.{u,t} φ)

/-- Projection to the coordinates of one summand after conjugation. -/
def project (i : Fin B.k) : (Fin n → ℂ) →ₗ[ℂ] (Fin (B.X i).rank → ℂ) where
  toFun v a := B.g.val.mulVec v (B.e ⟨i,a⟩)
  map_add' := by intros; funext; simp [mulVec_add]
  map_smul' := by intros; funext; simp [mulVec_smul]

theorem project_apply (i : Fin B.k) (z) (v : Fin n → ℂ) :
    B.project i ((φ.val z).val.mulVec v) = ((B.X i).rep.val z).val.mulVec (B.project i v) := by
  have h : B.g.val * (φ.val z).val = reindex B.e B.e
      (blockDiagonal' fun j => ((B.X j).rep.val z).val) * B.g.val := by
    rw [← B.diag,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  funext a
  change (B.g.val.mulVec ((φ.val z).val.mulVec v)) (B.e ⟨i,a⟩) = _
  rw [mulVec_mulVec,h,← mulVec_mulVec]
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp B.e,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [reindex_apply,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal'_apply_eq]
    rfl
  · intro j _ hji
    simp [reindex_apply,blockDiagonal'_apply_ne _ _ _ hji.symm]
  · simp

private theorem test_vector (i : Fin B.k) (v : Fin n → ℂ) (a : Fin (B.X i).rank) :
    B.project i ((B.g⁻¹).val.mulVec v) a = v (B.e ⟨i,a⟩) := by
  change B.g.val.mulVec ((B.g⁻¹).val.mulVec v) _ = _
  rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

/-- An irreducible action cannot have two distinct positive-dimensional summands. -/
theorem single (irr : ∀ U : Submodule ℂ (Fin n → ℂ),
    (∀ z, ∀ v ∈ U, (φ.val z).val.mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) :
    Subsingleton (Fin B.k) := by
  refine ⟨fun i j => ?_⟩
  by_contra hne
  let a : Fin (B.X i).rank := ⟨0,(B.X i).pos⟩
  let b : Fin (B.X j).rank := ⟨0,(B.X j).pos⟩
  have h := irr (LinearMap.ker (B.project i)) (by
    intro z v hv
    rw [LinearMap.mem_ker,B.project_apply,LinearMap.mem_ker.mp hv,mulVec_zero])
  rcases h with h|h
  · let v : Fin n → ℂ := Pi.single (B.e ⟨j,b⟩) 1
    have hk : (B.g⁻¹).val.mulVec v ∈ LinearMap.ker (B.project i) := by
      rw [LinearMap.mem_ker]
      funext x
      rw [B.test_vector]
      exact Pi.single_eq_of_ne (fun hx => hne (congrArg Sigma.fst (B.e.injective hx))) _
    rw [h,Submodule.mem_bot] at hk
    have hh := B.test_vector j v b
    rw [hk] at hh
    simp [v] at hh
  · let v : Fin n → ℂ := fun _ => 1
    have hk : (B.g⁻¹).val.mulVec v ∈ LinearMap.ker (B.project i) := h.symm ▸ Submodule.mem_top
    have hh := B.test_vector i v a
    rw [LinearMap.mem_ker.mp hk] at hh
    exact zero_ne_one (α := ℂ) hh

/-- A bounded Weil image forces unit determinant norm on every diagonal block. -/
theorem det_norm (hφ : TemperedL φ) (i : Fin B.k) (w : weilSubgroup F E) :
    ‖(((B.X i).rep.val (w,1)).val.det)‖ = 1 := by
  let d := determinantLClass (lClassOf (B.X i).rep)
  let c : Fin (B.X i).rank → Fin n := fun a => B.e ⟨i,a⟩
  let f : ComplexGL n → ℝ := fun g =>
    ‖((B.g.val * g.val * (B.g⁻¹).val).submatrix c c).det‖
  have hf : Continuous f := (((continuous_const.mul Units.continuous_val).mul
    continuous_const).matrix_submatrix c c).matrix_det.norm
  have hdet (x : weilSubgroup F E) : f (lWeil φ.val x) = ‖(d x : ℂ)‖ := by
    change ‖((B.g.val * (φ.val (x,1)).val * (B.g⁻¹).val).submatrix c c).det‖ = _
    rw [B.diag]
    have he : (reindex B.e B.e (blockDiagonal' fun j =>
        ((B.X j).rep.val (x,1)).val)).submatrix c c = ((B.X i).rep.val (x,1)).val := by
      ext a b
      simp [c,reindex_apply]
    rw [he]
    rfl
  obtain ⟨M,hM⟩ := (IsCompact.image hφ hf).bddAbove
  have le (x : weilSubgroup F E) : ‖(d x : ℂ)‖ ≤ 1 := by
    by_contra! ht
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M ht
    have hl : f (lWeil φ.val (x ^ k)) ≤ M :=
      hM ⟨_,subset_closure (Set.mem_range_self (x ^ k)),rfl⟩
    rw [hdet,map_pow,Units.val_pow_eq_pow_val,norm_pow] at hl
    exact hk.not_ge hl
  change ‖(d w : ℂ)‖ = 1
  apply le_antisymm (le w)
  have hx := le w⁻¹
  rw [map_inv,Units.val_inv_eq_inv_val,norm_inv,inv_le_one₀ (norm_pos_iff.mpr (d w).ne_zero)] at hx
  exact hx

end BlockDecomposition

/-- A tempered irreducible base has the full character of a single block. -/
theorem Shape.baseBlock {A : ARep nonarchimedean (weilSubgroup F E) n} (s : Shape A) :
    ∃ X : ArtinBlock.{u,t} F E, ∀ w b a,
      Matrix.trace (s.base.val ((w,b),a)).val = Matrix.trace (X.rep.val (w,b)).val := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} (associatedArtinRep s.base) s.pos
  have := B.single (by
    intro U hU
    apply s.irreducible
    rintro ⟨⟨w,b⟩,a⟩ v hv
    rw [tempered_eval s.tempered]
    exact hU _ v hv)
  let i := (B.e.symm ⟨0,s.pos⟩).1
  refine ⟨B.X i,fun w b a => ?_⟩
  rw [tempered_eval s.tempered,B.trace,Finset.sum_eq_single i]
  · intro j _ hne
    exact (hne (Subsingleton.elim j i)).elim
  · simp

end Langlands.Endoscopy.CoTempered.MixedOperators
