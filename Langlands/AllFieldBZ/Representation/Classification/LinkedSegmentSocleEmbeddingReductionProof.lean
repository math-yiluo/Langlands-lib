import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleGluingProof
import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentSocleEmbeddingReductionStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductSlotReplacement
import Langlands.AllFieldBZ.Representation.Parabolic.ProductInductionFiltration
import Langlands.Representation.Filtration.IrreducibleEmbedding

/-! The adjacent linked-pair reduction for embeddings into an ordered product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory LocalFieldPackage.TopologicalData AdjacentSegmentSwapLifting

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

set_option maxHeartbeats 1400000 in
/-- Regroup at the preceding pair and filter its slot by the forward
two-factor filtration. The original irreducible embeds in one of the two
resulting replacement products. -/
theorem linkedSegmentSocleEmbeddingReduction_of_gluing
    (hglue : LinkedSegmentSocleGluingStatement.{uF,uV} F T) :
    LinkedSegmentSocleEmbeddingReductionStatement.{uF,uV} F T := by
  let _ := T.topology
  intro n d π j h hp hd
  obtain ⟨hsoc, hπ, f, hf⟩ := hd
  let D := d.shape.adjacentMerge j h
  let k₀ := d.shape.adjacentMergeIndex j h
  let m := mergedFiber d j h
  have hm : m.length = 2 := mergedFiber_length d j h
  have hprec : (m.segments ⟨0, by omega⟩).Precedes (m.segments ⟨1, by omega⟩) := by
    rw [mergedFiber_segments_zero, mergedFiber_segments_one]
    exact hp
  obtain ⟨U, I, a, hUI, ha, haSoc, s, i, i', hii, ⟨ε⟩, g, hg⟩ :=
    hglue _ m hm (directFiber_socles d j h hsoc k₀) hprec
  rw [mergedFiber_segments_zero, mergedFiber_segments_one] at hUI
  obtain ⟨E⟩ := regroup_direct d j h
  let ρ := fun k => (directFiber d j h k).induced.representation
  have hρ : ∀ k, IsSmooth (ρ k) := fun k => (directFiber d j h k).induced.isSmooth
  let e := SmoothRep.equivOfIso E
  let eF := Parabolic.productSlotFiltration T D ρ k₀ s
  obtain ⟨i₀, b, hb⟩ := eF.exists_injective_graded (e.toIntertwiningMap.comp f)
    hπ (e.injective.comp hf)
  have hmatch : i₀ = i ∨ i₀ = i' := by omega
  rcases hmatch with hmatch | hmatch
  · subst i₀
    let A := replacementFiber d j h a
    have hIso (k : ({k₀}ᶜ : Set (Fin D.length))) :
        (ρ k).Equiv (A k).induced.representation := by
      change (directFiber d j h k).induced.representation.Equiv
        (replacementFiber d j h a k).induced.representation
      rw [replacementFiber_of_ne d j h a k k.property]
      exact Representation.Equiv.refl _
    have ε' : a.induced.representation.Equiv (A k₀).induced.representation := by
      change a.induced.representation.Equiv
        (replacementFiber d j h a (d.shape.adjacentMergeIndex j h)).induced.representation
      rw [replacementFiber_at_slot]
      exact Representation.Equiv.refl _
    obtain ⟨u, hu⟩ := Parabolic.exists_injective_productSlotFiltration_graded T D ρ k₀ s
      (fun k => (A k).induced.representation) i hIso
      (ε'.toIntertwiningMap.comp ε.toIntertwiningMap) (ε'.injective.comp ε.injective) hρ
    obtain ⟨Q⟩ := SegmentProductDatum.nonempty_concatenate_induced_iso D A
    let q := SmoothRep.equivOfIso Q.symm
    refine Or.inr ⟨U, I, SegmentProductDatum.concatenate D A, hUI, ?_,
      SegmentProductDatum.concatenate_hasSegmentSocles D A
        (replacementFiber_socles d j h a hsoc haSoc),
      hπ, q.toIntertwiningMap.comp (u.comp b), q.injective.comp (hu.comp hb)⟩
    rw [concatenate_replacementFiber_segments, ha]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · subst i₀
    let A := swappedFiber d j h
    have hIso (k : ({k₀}ᶜ : Set (Fin D.length))) :
        (ρ k).Equiv (A k).induced.representation := by
      change (directFiber d j h k).induced.representation.Equiv
        (swappedFiber d j h k).induced.representation
      rw [swappedFiber_eq_of_ne d j h k (fun hv => k.property (Fin.ext hv))]
      exact Representation.Equiv.refl _
    let m' := m.permute (m.shape.adjacentSwap 0 (mergedFiber_swap_bound d j h))
    have ε' : m'.induced.representation.Equiv
        (A k₀).induced.representation := by
      change ((mergedFiber d j h).permute
        ((mergedFiber d j h).shape.adjacentSwap 0 (mergedFiber_swap_bound d j h))).induced.representation.Equiv
        (swappedFiber d j h (d.shape.adjacentMergeIndex j h)).induced.representation
      rw [swappedFiber_eq_permute]
      exact Representation.Equiv.refl _
    obtain ⟨u, hu⟩ := Parabolic.exists_injective_productSlotFiltration_graded T D ρ k₀ s
      (fun k => (A k).induced.representation) i' hIso
      (ε'.toIntertwiningMap.comp g) (ε'.injective.comp hg) hρ
    obtain ⟨Q⟩ := regroup_swapped d j h
    let q := SmoothRep.equivOfIso Q.symm
    exact Or.inl ⟨hsoc.permute _, hπ, q.toIntertwiningMap.comp (u.comp b),
      q.injective.comp (hu.comp hb)⟩

/-- The local adjacent linked-pair rule for an actual irreducible embedding. -/
theorem linkedSegmentSocleEmbeddingReduction (F : LocalFieldPackage.{uF})
    (T : F.TopologicalData) : LinkedSegmentSocleEmbeddingReductionStatement.{uF,uV} F T :=
  linkedSegmentSocleEmbeddingReduction_of_gluing T (linkedSegmentSocleGluing F T)

end Langlands.AllFieldBZ.Classification
