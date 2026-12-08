import Langlands.Representation.Archimedean.AdmissibleProductTensor
import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.Archimedean.UnitaryCompactAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointGroupedPartial

/-!
# Grouped compact slices of a contiguous refinement

Admissibility of the inner inductions bounds the span of each family of partial slices.
Interpolation in the outer block variables then gives product membership.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}

private def compactBlock (i : Fin B.length) : unitaryCompact F (B.size i) →* leviCompact F B where
  toFun k := ⟨Pi.mulSingle i k.val, blockSingle_mem_leviCompact k.property⟩
  map_one' := Subtype.ext (Pi.mulSingle_one i)
  map_mul' k l := by
    apply Subtype.ext
    change (Pi.mulSingle i (k.val * l.val) : B.Levi F) =
      Pi.mulSingle i k.val * Pi.mulSingle i l.val
    exact blockSingle_mul (F := F) (B := B) i k.val l.val

private def compactBlockMatrix (i : Fin B.length) :
    Matrix.unitaryGroup (Fin (B.size i)) F →* Matrix.unitaryGroup (Fin N) F :=
  (unitaryCompactMatrix F N).comp ((compactLeviInclusion B).comp
    ((compactBlock i).comp (matrixUnitaryToCompact F (B.size i))))

private theorem continuous_compactBlockMatrix (i : Fin B.length) :
    Continuous (compactBlockMatrix (F := F) i) := by
  have hBlock : Continuous (compactBlock (F := F) i) := by
    change Continuous fun k : unitaryCompact F (B.size i) =>
      (⟨Pi.mulSingle i k.val, blockSingle_mem_leviCompact k.property⟩ : leviCompact F B)
    exact ((continuous_mulSingle (A := fun j => GeneralLinear (B.size j) F) i).comp
      continuous_subtype_val).subtype_mk _
  have hLevi : Continuous (compactLeviInclusion (F := F) B) := by
    change Continuous fun q : leviCompact F B =>
      (⟨B.leviEmbedding F q.val, leviEmbedding_mem_unitaryCompact_of_mem q.property⟩ :
        unitaryCompact F N)
    exact ((B.leviEmbeddingContinuous F).continuous.comp continuous_subtype_val).subtype_mk _
  exact (continuous_unitaryCompactMatrix F N).comp
    (hLevi.comp (hBlock.comp (continuous_matrixUnitaryToCompact F (B.size i))))

private theorem toUnits_compactBlockMatrix (i : Fin B.length)
    (q : Matrix.unitaryGroup (Fin (B.size i)) F) :
    Unitary.toUnits (compactBlockMatrix i q) =
      B.leviEmbedding F (Pi.mulSingle i (Unitary.toUnits q)) :=
  toUnits_unitaryCompactMatrix _ _ _

private theorem groupedSlice_one (δ : ∀ i, Blocks F (S i)) (s : Fin B.length → ℂ)
    (v : ∀ i, Fin (S i).length → ℝ) (κ : ∀ i, CompactFactor F (B.size i))
    (hδ : ∀ i, IsAdmissibleGKModule (inducedRep (δ i) (fun j => (v i j : ℂ))))
    (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s)) :
    slice B s f.val 1 ∈ leviSpan (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))) := by
  let t := refinedParameter B S v s
  let U := inducedKFinite (flattenedBlocks δ) t
  let V (i : Fin B.length) := inducedKFinite (δ i) (fun j => (v i j : ℂ))
  let ρ := inducedRep (flattenedBlocks δ) t
  have bound (i : Fin B.length) : ∃ A : Submodule ℂ (GeneralLinear (B.size i) F → ℂ),
      FiniteDimensional ℂ A ∧ A ≤ V i ∧ ∀ m : B.Levi F, slicePartial s 1 i m f.val ∈ A := by
    let e : U →ₗ[ℂ] (B.Levi F → V i) := LinearMap.pi fun m =>
      ((slicePartial s 1 i m).comp U.subtype).codRestrict (V i) fun u =>
        groupedPartialSlice F N B S δ s v u 1 i m (κ i)
    let r := ρ.comp (compactBlockMatrix i)
    have he (q : Matrix.unitaryGroup (Fin (B.size i)) F) (u : U) (m : B.Levi F) :
        e (r q u) m = inducedRep (δ i) (fun j => (v i j : ℂ)) q (e u m) := by
      apply Subtype.ext
      funext x
      change slice B s (Whittaker.rightTranslation ℂ (GeneralLinear N F)
          (Unitary.toUnits (compactBlockMatrix i q)) u.val) 1 (Function.update m i x) =
        slice B s u.val 1 (Function.update m i (x * Unitary.toUnits q))
      have hq : (Pi.mulSingle i (Unitary.toUnits q) : B.Levi F) ∈ leviCompact F B :=
        blockSingle_mem_leviCompact q.property
      rw [leviCompact, Subgroup.mem_pi] at hq
      rw [toUnits_compactBlockMatrix, PrincipalSeries.slice_rightTranslation_one,
        PrincipalSeries.update_mul_mulSingle, PrincipalSeries.slice_mul_unitary s u.val 1 _ _
          (fun j => hq j (Set.mem_univ j)), mul_one]
    have hr (u : U) (ℓ : U →ₗ[ℂ] ℂ) :
        Continuous fun q : Matrix.unitaryGroup (Fin (B.size i)) F => ℓ (r q u) :=
      (kFiniteRep_continuous (inducedSpace (flattenedBlocks δ) t) (fun _ hg => hg.1)
        (fun k _ _ hg => rightTranslation_mem_inducedSpace hg k) u ℓ).comp
        (continuous_compactBlockMatrix i)
    have hfinite : FiniteVectors.IsFiniteVector r f := by
      have : FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ f) :=
        kFiniteRep_isFiniteVector (inducedSpace (flattenedBlocks δ) t)
          (fun k _ _ hg => rightTranslation_mem_inducedSpace hg k) f
      apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ f)
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      exact FiniteVectors.action_mem_orbitSpan ρ (compactBlockMatrix i q) f
    let W := Submodule.span ℂ (Set.range (e f))
    have : FiniteDimensional ℂ W := finiteDimensional_span_range_of_compactCoordinates
      r (inducedRep (δ i) (fun j => (v i j : ℂ))) (hδ i) hr e he f hfinite
    refine ⟨W.map (V i).subtype, inferInstance, ?_, ?_⟩
    · rintro _ ⟨w, _, rfl⟩
      exact w.property
    · intro m
      exact ⟨e f m, Submodule.subset_span ⟨m, rfl⟩, rfl⟩
  choose A hfin hle hmem using bound
  let : ∀ i, FiniteDimensional ℂ (A i) := hfin
  exact leviSpan_mono hle (mem_leviSpan_of_partial fun m i => hmem i m)

/-- The compact slices of a flattened induction lie in the product span of the
admissible inner inductions. -/
def GroupedCompactSlicesStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ i, Blocks F (S i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (S i).length → ℝ)
    (_κ : ∀ i, CompactFactor F (B.size i)),
    (∀ i, IsAdmissibleGKModule (inducedRep (δ i) (fun j => (v i j : ℂ)))) →
    ∀ (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s))
      (k : unitaryCompact F N),
      slice B s f.val k.val ∈ leviSpan (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ)))

theorem groupedCompactSlices : GroupedCompactSlicesStatement := by
  intro F _ N B S δ s v κ hδ f k
  let f' := inducedRep (flattenedBlocks δ) (refinedParameter B S v s)
    (unitaryCompactMatrix F N k) f
  have he : slice B s f'.val 1 = slice B s f.val k.val := by
    change slice B s (Whittaker.rightTranslation ℂ (GeneralLinear N F)
      (Unitary.toUnits (unitaryCompactMatrix F N k)) f.val) 1 = _
    rw [toUnits_unitaryCompactMatrix, PrincipalSeries.slice_rightTranslation_one]
  rw [← he]
  exact groupedSlice_one δ s v κ hδ f'

end Langlands.NormalizedIntertwining.Archimedean
