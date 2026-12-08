import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction

/-! # Smoothness in block coordinates and equivariance under Weyl reindexing -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct
open Set

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear BlockUniformGrowth Stages

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

/-- Smoothness in the matrix model gives continuity on the block Levi. -/
theorem Stages.IsLeviSmooth.continuous {H : B.Levi F → ℂ} (h : IsLeviSmooth B H) :
    Continuous H := by
  have hval : Continuous (fun m : B.Levi F =>
      (B.leviEmbedding F m : Matrix (Fin N) (Fin N) F)) :=
    Units.continuous_val.comp (B.leviEmbeddingContinuous F).continuous
  have he : (leviExtension B H ∘ fun m : B.Levi F =>
      (B.leviEmbedding F m).val) = H := funext (leviExtension_leviEmbedding B H)
  rw [← he]
  exact h.continuousOn.comp_continuous hval (leviEmbedding_mem_leviOpen B)

/-- Fixing all other blocks of a smooth Levi function gives a smooth block function. -/
theorem Stages.IsLeviSmooth.contMDiff_update {H : B.Levi F → ℂ} (h : IsLeviSmooth B H)
    (m : B.Levi F) (i : Fin B.length) :
    ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (fun a => H (Function.update m i a)) := by
  let m₀ : B.Levi F := Function.update m i 1
  let L (y : Matrix (Fin (B.size i)) (Fin (B.size i)) F) : Matrix (Fin N) (Fin N) F :=
    (B.leviEmbedding F m₀ : Matrix (Fin N) (Fin N) F) * LeviTensor.blockInclusionMatrix i y
  have hL : ContDiff ℝ ∞ L := contDiff_const.mul (LeviTensor.contDiff_blockInclusionMatrix i)
  have he (a : Langlands.GeneralLinear (B.size i) F) :
      L a.val = (B.leviEmbedding F (Function.update m i a)).val := by
    have hl : m₀ * LeviTensor.blockSingle i a = Function.update m i a := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [m₀, Pi.mul_apply, Function.update_self, LeviTensor.blockSingle_same, one_mul]
      · simp only [m₀, Pi.mul_apply, Function.update_of_ne hj, LeviTensor.blockSingle_ne hj,
          mul_one]
    change (B.leviEmbedding F m₀).val * LeviTensor.blockInclusionMatrix i a.val = _
    rw [LeviTensor.blockInclusionMatrix_val, ← Units.val_mul, ← map_mul, hl]
  refine contMDiff_of_contDiffOn (ψ := leviExtension B H ∘ L)
    (h.comp hL.contDiffOn (fun y hy => ?_)) (fun a => ?_)
  · change IsUnit y at hy
    rw [← hy.unit_spec, he]
    exact leviEmbedding_mem_leviOpen B _
  · change _ = leviExtension B H (L a.val)
    rw [he, leviExtension_leviEmbedding]

/-- Pulling a function back along the inverse of Levi reindexing preserves smoothness. -/
theorem Stages.IsLeviSmooth.reindex {H : B.Levi F → ℂ} (h : IsLeviSmooth B H)
    (σ : Equiv.Perm (Fin B.length)) :
    IsLeviSmooth (permutedShape B σ) (fun m => H ((reindexLevi B σ).symm m)) := by
  let e := B.blockPermutation σ⁻¹
  let L : Matrix (Fin N) (Fin N) F →ₗ[ℝ] Matrix (Fin N) (Fin N) F :=
    { toFun := fun y => y.submatrix e e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd (y : Matrix (Fin N) (Fin N) F) (i : Fin B.length) :
      diagBlock B (σ.symm i) (L y) = diagBlock (permutedShape B σ) i y := by
    ext a b
    change y (e (B.index (σ⁻¹ i) a)) (e (B.index (σ⁻¹ i) b)) = _
    simp only [e, BlockShape.blockPermutation_index, diagBlock, Matrix.submatrix_apply,
      permutedShape]
  have hm : MapsTo L (leviOpen (F := F) (permutedShape B σ)) (leviOpen B) := by
    intro y hy j
    obtain ⟨i, rfl⟩ := σ.symm.surjective j
    rw [hd y i]
    exact hy i
  refine (h.comp L.toContinuousLinearMap.contDiff.contDiffOn hm).congr fun y hy => ?_
  change leviExtension (permutedShape B σ) _ y = leviExtension B H (L y)
  rw [leviExtension_of_mem B _ (hm hy),
    leviExtension_of_mem (permutedShape B σ) _ hy]
  congr 1
  apply (reindexLevi (F := F) B σ).injective
  rw [MulEquiv.apply_symm_apply]
  funext i
  apply Units.ext
  change (hy i).unit.val = ((hm hy (σ.symm i)).unit).val
  rw [IsUnit.unit_spec, IsUnit.unit_spec, hd y i]

/-- The compact action and the one-factor derivative law transport along Weyl reindexing. -/
theorem IsLeviRealization.permuted
    {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)} (hρ : IsLeviRealization ρ)
    (σ : Equiv.Perm (Fin B.length)) : IsLeviRealization (permutedRealization σ ρ) := by
  let e : LeviCoefficients π ≃ₗ[ℂ] LeviCoefficients (permutedBlocks σ π) :=
    PiTensorProduct.reindex ℂ (fun j => (π j).KFinite) σ
  refine ⟨fun v => (hρ.1 (e.symm v)).reindex σ, ?_, ?_⟩
  · intro q v' m'
    let t := Equiv.piCongrLeft' (fun j => Matrix.unitaryGroup (Fin (B.size j)) F) σ
    obtain ⟨q₀, rfl⟩ := t.surjective q
    obtain ⟨v, rfl⟩ := e.surjective v'
    obtain ⟨m, rfl⟩ := (reindexLevi B σ).surjective m'
    have he : PiTensorProduct.map (fun j => (permutedBlocks σ π j).gkRep (t q₀ j)) (e v) =
        e (PiTensorProduct.map (fun j => (π j).gkRep (q₀ j)) v) :=
      PiTensorProduct.map_reindex (fun j => (π j).gkRep (q₀ j)) σ v
    have hm : reindexLevi B σ m *
        (fun j => Unitary.toUnits (t q₀ j) : (permutedShape B σ).Levi F) =
        reindexLevi B σ (m * fun j => Unitary.toUnits (q₀ j)) := rfl
    rw [he, hm]
    change permutedRealization σ ρ (PiTensorProduct.reindex ℂ (fun j => (π j).KFinite) σ _)
      (reindexLevi B σ m) = permutedRealization σ ρ
        (PiTensorProduct.reindex ℂ (fun j => (π j).KFinite) σ v) (reindexLevi B σ _)
    simpa only [permutedRealization_apply_reindex] using hρ.2.1 q₀ v m
  · intro i X w m'
    change Fin B.length at i
    let t : (∀ j, (π j).KFinite) ≃
        (∀ j, (permutedBlocks σ π j).KFinite) :=
      Equiv.piCongrLeft' (fun j => (π j).KFinite) σ
    obtain ⟨v, rfl⟩ := t.surjective w
    obtain ⟨m, rfl⟩ := (reindexLevi B σ).surjective m'
    have ht (u : ∀ j, (π j).KFinite) :
        e (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ (t u) :=
      PiTensorProduct.reindex_tprod σ u
    have hv (a : (π (σ.symm i)).KFinite) :
        t (Function.update v (σ.symm i) a) = Function.update (t v) i a :=
      Function.piCongrLeft'_update _ σ v i a
    have hm (a : Langlands.GeneralLinear (B.size (σ.symm i)) F) :
        reindexLevi B σ (Function.update m (σ.symm i) a) =
          Function.update (reindexLevi B σ m) i a :=
      Function.piCongrLeft'_update _ σ m i a
    have he (u : LeviCoefficients π) (x : B.Levi F) :
        permutedRealization σ ρ (e u) (reindexLevi B σ x) = ρ u x :=
      permutedRealization_apply_reindex σ u x
    have hl : (fun a => permutedRealization σ ρ (PiTensorProduct.tprod ℂ (t v))
        (Function.update (reindexLevi B σ m) i a)) =
        fun a => ρ (PiTensorProduct.tprod ℂ v) (Function.update m (σ⁻¹ i) a) := by
      funext a
      rw [← ht v, ← hm a, he]
      rfl
    change permutedRealization σ ρ
        (PiTensorProduct.tprod ℂ (Function.update (t v) i
          (blockDerivative (π (σ.symm i)) X (v (σ.symm i))))) (reindexLevi B σ m) =
        rightDerivative (matrixModel F (B.size (σ.symm i))) X _ (m (σ.symm i))
    with_unfolding_all rw [← hv (blockDerivative (π (σ.symm i)) X (v (σ.symm i))),
      ← ht (Function.update v (σ.symm i) (blockDerivative (π (σ.symm i)) X (v (σ.symm i)))),
      he, hl]
    exact hρ.2.2 (σ.symm i) X v m

end Langlands.NormalizedIntertwining.Archimedean
