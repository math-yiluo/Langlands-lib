import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInducedBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInductionAdmissibility
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-!
# Induction in stages in the scalar model

Grouping a contiguous refinement into inner coefficient blocks gives the same
compact-finite functions as the flattened normalized induction.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}

/-- The normalized inductions of the inner blocks, as coefficient blocks of the outer shape. -/
def groupedInductionBlocks (δ : ∀ i, Blocks F (S i)) (v : ∀ i, Fin (S i).length → ℝ) :
    Blocks F B := fun i => normalizedInductionBlock (δ i) (fun j => (v i j : ℂ))

private theorem coarseUnipotent_le_flattened (B : BlockShape N) (S : BlockRefinement B) :
    B.unipotentSubgroup F ≤ (B.flatten S).unipotentSubgroup F := by
  intro u hu
  rw [← Parabolic.flattenedUnipotentComparison F N B S]
  obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.mp hu
  refine (Parabolic.mem_leviPreimage_iff F B _ q.val).mpr ⟨q.property, ?_⟩
  change B.leviProjection F q ∈ refinedUnipotent F B S
  rw [MonoidHom.mem_ker.mp hq]
  exact one_mem _

private theorem slice_parabolic_compact (s : Fin B.length → ℂ) {f : GeneralLinear N F → ℂ}
    (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    (p : B.parabolic F) (k : unitaryCompact F N) :
    slice B s f (p.val * k.val) = inducingCharacter B s (B.leviProjection F p) •
      fun m => slice B s f k.val (m * B.leviProjection F p) := by
  funext m
  have h := apply_parabolic_of_invariant (f := fun g => f (g * k.val))
    (fun u hu g => by rw [mul_assoc, hf u hu]) (B.leviInParabolic F m * p)
  rw [map_mul, BlockShape.leviProjection_section] at h
  have hm : f (B.leviEmbedding F m * (p.val * k.val)) =
      f (B.leviEmbedding F (m * B.leviProjection F p) * k.val) := by
    change f (((B.leviInParabolic F m).val * p.val) * k.val) = _ at h
    simpa only [BlockShape.leviInParabolic_val, mul_assoc] using h
  simp only [slice, Pi.smul_apply, smul_eq_mul, hm, inducingCharacter_mul]
  field_simp [inducingCharacter_ne_zero]

/-- Grouping and flattening give equal compact-finite subspaces of scalar
functions on the ambient group. -/
def NormalizedInductionStagesStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (_κ : CompactFactor F N) (_κi : ∀ i, CompactFactor F (B.size i))
    (δ : ∀ i, Blocks F (S i)) (v : ∀ i, Fin (S i).length → ℝ),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) → ∀ s : Fin B.length → ℂ,
    inducedKFinite (groupedInductionBlocks δ v) s =
      inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s)

theorem normalizedInductionStages : NormalizedInductionStagesStatement := by
  intro F _ N B S κ κi δ v hδ s
  apply le_antisymm
  · intro f hf
    have hcov := hf.1.2 []
    refine flattenGroupedInduction F N κ B S δ s v f hf.1.1 hf.2 hcov.1 fun g => ?_
    have hslice := hcov.2 g
    rw [leviProduct_eq_leviSpan] at hslice
    refine leviSpan_mono (U := fun i => (groupedInductionBlocks δ v i).space) (fun i w hw => ?_) hslice
    exact hw.1.2 []
  · intro f hf
    have hU (u : GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F) (g : GeneralLinear N F) :
        f (u * g) = f g := (hf.1.2 []).1 u (coarseUnipotent_le_flattened B S hu) g
    have hcomp (k : unitaryCompact F N) : slice B s f k.val ∈ leviProduct (groupedInductionBlocks δ v) := by
      have hk := groupedAdmissibleCompactSlices F N B S δ s v κi hδ ⟨f, hf⟩ k
      rw [leviProduct_eq_leviSpan]
      refine leviSpan_mono (fun i => ?_) hk
      rw [← normalizedInductionBlock_kFinite F (B.size i) (S i) (δ i) (fun j => (v i j : ℂ))]
      exact inf_le_left
    refine smoothCovariantKFiniteInduced F N κ B (groupedInductionBlocks δ v) s f hf.1.1
      ⟨hU, fun g => ?_⟩ hf.2
    obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
    have hk := hcomp k
    rw [slice_parabolic_compact s hU p k, leviProduct_eq_leviSpan] at ⊢
    rw [leviProduct_eq_leviSpan] at hk
    exact Submodule.smul_mem _ _ (translate_mem_leviSpan (fun i w hw =>
      (groupedInductionBlocks δ v i).translate _ w hw) hk)

/-- Induction in stages as the identity of underlying scalar functions. -/
def normalizedInductionStagesEquiv (κ : CompactFactor F N) (κi : ∀ i, CompactFactor F (B.size i))
    (δ : ∀ i, Blocks F (S i)) (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) (s : Fin B.length → ℂ) :
    inducedKFinite (groupedInductionBlocks δ v) s ≃ₗ[ℂ]
      inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s) :=
  LinearEquiv.ofEq _ _ (normalizedInductionStages F N B S κ κi δ v hδ s)

theorem normalizedInductionStagesEquiv_intertwiner (κ : CompactFactor F N)
    (κi : ∀ i, CompactFactor F (B.size i)) (δ : ∀ i, Blocks F (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep)
    (s : Fin B.length → ℂ) :
    (normalizedInductionStagesEquiv κ κi δ v hδ s).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners (inducedRep (groupedInductionBlocks δ v) s)
        (inducedLie (groupedInductionBlocks δ v) s)
        (inducedRep (flattenedBlocks δ) (refinedParameter B S v s))
        (inducedLie (flattenedBlocks δ) (refinedParameter B S v s)) := by
  let E := normalizedInductionStagesEquiv κ κi δ v hδ s
  apply mem_coefficientIntertwiners_of_real E.toLinearMap (fun _ _ => Subtype.ext rfl)
  intro X f
  apply Subtype.ext
  change (inducedLie (groupedInductionBlocks δ v) s (1 ⊗ₜ X) f).val =
    (inducedLie (flattenedBlocks δ) (refinedParameter B S v s) (1 ⊗ₜ X) (E f)).val
  rw [inducedLie, inducedLie, kFiniteLie_one_tmul_apply_coe, kFiniteLie_one_tmul_apply_coe]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
