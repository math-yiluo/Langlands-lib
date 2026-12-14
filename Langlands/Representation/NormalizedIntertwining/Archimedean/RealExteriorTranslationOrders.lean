import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorBlockTranslation
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels

/-! # Both orders of exterior translation for real block induction -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Archimedean.JacquetTranslation
open scoped TensorProduct _root_.Topology
open private translationTensorMatrix from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
attribute [local instance 100] LieRing.ofAssociativeRing

section Zero
variable {n : ℕ} (u : TranslationFrame n) (m : ℕ)

theorem TranslationFrame.action_degree_zero (g : Langlands.GeneralLinear n ℝ)
    (x : TranslationTensorIndex n 0 m → ℂ) : u.action 0 m g x = x := by
  obtain ⟨y,rfl⟩ := (u.chart 0 m).surjective x
  rw [u.action_chart]
  suffices translationTensorRep n 0 m (TranslationFrame.complexMatrix g) = translationTensorRep n 0 m 1 by
    rw [this, map_one]; rfl
  apply (translationTensorBasis n 0 m).ext
  intro i
  apply (translationTensorBasis n 0 m).repr.injective
  ext j
  simp only [translationTensorMatrix, minorMat_apply, Matrix.det_isEmpty]

theorem TranslationFrame.derivative_degree_zero (a : Matrix (Fin n) (Fin n) ℝ)
    (x : TranslationTensorIndex n 0 m → ℂ) : u.derivative 0 m a x = 0 := by
  have h := u.slope 0 m a x
  simp only [u.action_degree_zero, sub_self, smul_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The embedding for a block which is left unchanged. -/
theorem realBlockTensorEmbedding_zero (b : Block ℝ n) :
    RealBlockTensorEmbedding b b (u.pair 0 m) := by
  let X := TranslationTensorIndex n 0 m → ℂ
  let idx : TranslationTensorIndex n 0 m := fun _ => (⟨∅,rfl⟩,⟨∅,rfl⟩)
  let t : X := fun _ => 1
  let f := (TensorProduct.mk ℂ (↥b.KFinite) X).flip t
  have hf (x : b.KFinite) : f x = x ⊗ₜ[ℂ] t := rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · let r := (TensorProduct.rid ℂ (↥b.KFinite)).toLinearMap.comp
      (LinearMap.lTensor (↥b.KFinite) (LinearMap.proj idx : X →ₗ[ℂ] ℂ))
    have he (x : b.KFinite) : r (f x) = x := by
      rw [hf, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      exact one_smul ℂ _
    exact Function.LeftInverse.injective (g := r) he
  · intro k x
    change f (b.gkRep (unitaryCompactMatrix ℝ n k) x) =
      TensorProduct.map (b.gkRep (unitaryCompactMatrix ℝ n k)) (u.action 0 m k.val) (f x)
    rw [hf, hf, TensorProduct.map_tmul, u.action_degree_zero]
  · intro a x
    change f (b.gkLie (1 ⊗ₜ[ℝ] a) x) = leviTensorSum (b.gkLie (1 ⊗ₜ[ℝ] a)) (u.derivative 0 m a) (f x)
    rw [hf, hf, leviTensorSum_tmul, u.derivative_degree_zero, TensorProduct.tmul_zero, add_zero]
end Zero

section Orders
variable {N : ℕ} {B : BlockShape N} (π π' : Blocks ℝ B) (s : Fin B.length → ℂ)
  (u : TranslationFrame N) (v : ∀ i, TranslationFrame (B.size i)) (p : Fin B.length → ℕ) (m : ℕ)

private theorem order_translation (hB : B.length = 2)
    (h : ∀ i, RealBlockTensorEmbedding (π i) (π' i) ((v i).pair (p i) m)) :
    (realInducedPairModule π' s).OccursAsSubquotient
      (realInducedTensorModule π s (u.pair (∑ i, p i) m)) := by
  let i : Fin B.length := ⟨0, by omega⟩
  let j : Fin B.length := ⟨1, by omega⟩
  have hij : i < j := by simp [i,j]
  have he : (∑ k, p k) = p i + p j := by
    have hu : (Finset.univ : Finset (Fin B.length)) = {i,j} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      dsimp [i,j]; omega
    rw [hu, Finset.sum_pair hij.ne]
  rw [he]
  exact realExteriorBlockTranslation (B := B) (i := i) (j := j) u (v i) (v j) (p i) (p j) m π π' s
    hB hij (h i) (h j)

variable (σ : Equiv.Perm (Fin B.length))
local notation "P" => permutedBlocks (B := B) σ π
local notation "Q" => permutedBlocks (B := B) σ π'
local notation "s'" => permutedParameter (B := B) σ s

/-- Use a single ambient tensor for the original and the permuted targets. -/
def RealExteriorTranslationOrdersStatement : Prop :=
  B.length = 2 →
  (∀ i, RealBlockTensorEmbedding (π i) (π' i) ((v i).pair (p i) m)) →
  (∃ f : InducedMap P s' π s, Function.Injective f.val) →
  let H := realInducedTensorModule π s (u.pair (∑ i, p i) m)
  (realInducedPairModule Q s').OccursAsSubquotient H ∧ (realInducedPairModule π' s).OccursAsSubquotient H

theorem realExteriorTranslationOrders : RealExteriorTranslationOrdersStatement π π' s u v p m σ := by
  rintro hB h ⟨f,hf⟩
  refine ⟨?_, order_translation π π' s u v p m hB h⟩
  have hperm := order_translation (B := permutedShape B σ) P Q s' u
    (fun i => v (σ⁻¹ i)) (fun i => p (σ⁻¹ i)) m hB (fun i => h (σ⁻¹ i))
  have hsum : (∑ i : Fin (permutedShape B σ).length, p (σ⁻¹ i)) = ∑ i, p i :=
    Equiv.sum_comp σ⁻¹ p
  rw [hsum] at hperm
  obtain ⟨Z, a, b, ha, hai, hb, hbs⟩ := hperm
  let F := u.pair (∑ i, p i) m
  have ht : (realInducedTensorModule P s' F).Intertwines (realInducedTensorModule π s F)
      (f.val.rTensor F.Space) := ModuleRep.tensorProduct_intertwines
        ((realInducedPairModule_intertwines P s' π s f.val).mpr f.property)
  exact ⟨Z, _, b, ht.comp ha, (Module.Flat.rTensor_preserves_injective_linearMap f.val hf).comp hai, hb, hbs⟩

#check RealExteriorTranslationOrdersStatement
end Orders
end Langlands.NormalizedIntertwining.Archimedean
