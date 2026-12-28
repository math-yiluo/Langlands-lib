import Langlands.Stabilization.Geometric.Descent.InvariantBlockBasis
import Langlands.Stabilization.Geometric.Descent.CentralSemisimple

/-! # Semisimple support in different bases of the same blocks -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

namespace DistributionBasis

variable (D : DistributionBasis ζ S T)

theorem partForm_span_iff (p : ζ.Part S) (s : Set (D.gamma p)) (v : D.U p) :
    v.val ∈ Submodule.span ℂ (D.partForm p '' s) ↔
      ∀ i, (D.A p).repr v i ≠ 0 → i ∈ s := by
  change (D.U p).subtype v ∈ Submodule.span ℂ (((D.U p).subtype ∘ D.A p) '' s) ↔ _
  rw [Set.image_comp, ← Submodule.map_span, Submodule.mem_map]
  simp only [Submodule.subtype_apply, Subtype.val_inj, exists_eq_right, Module.Basis.mem_span_image,
    Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]

/-- Part of a distribution space carried by a specified set of semisimple classes. -/
def overClasses (p : ζ.Part S) (L : Set (ζ.SS S)) :=
  ⨆ c ∈ L, D.blockSpace p c

theorem mem_overClasses (p : ζ.Part S) (L : Set (ζ.SS S)) (v : D.U p) :
    v.val ∈ D.overClasses p L ↔ ∀ i, (D.A p).repr v i ≠ 0 → D.semisimple ⟨p,i⟩ ∈ L := by
  let s : Set (D.gamma p) := {i | D.semisimple ⟨p,i⟩ ∈ L}
  have he : D.overClasses p L = Submodule.span ℂ (D.partForm p '' s) := by
    apply le_antisymm
    · refine iSup₂_le fun c hc => Submodule.span_mono (Set.image_mono ?_)
      intro i hi
      change D.semisimple ⟨p,i⟩ ∈ L
      rwa [show D.semisimple ⟨p,i⟩ = c from hi]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact le_biSup (f := D.blockSpace p) hi (Submodule.subset_span ⟨i, rfl, rfl⟩)
  rw [he]
  exact D.partForm_span_iff p s v

theorem transfer_overClasses (d : D.ΔE) (L : Set (ζ.SS S)) :
    D.endoscopic d ∈ D.overClasses d.1 L ↔
      ∀ g ∈ (D.transfer d).support, D.semisimple g ∈ L := by
  unfold endoscopic transfer
  rw [mem_overClasses, Finsupp.support_embDomain]
  constructor
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hg
    exact h i (Finsupp.mem_support_iff.mp hi)
  · intro h i hi
    exact h _ (Finset.mem_map.mpr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩)

theorem semisimplePart_subset (d : D.ΔE) (Y : Set (G.Points S)) :
    D.semisimplePart d ⊆ Y ↔ D.endoscopic d ∈ D.overClasses d.1 {c | c.val ⊆ Y} := by
  rw [transfer_overClasses, semisimplePart]
  simp only [Set.iUnion_subset_iff, Set.mem_ofPred_eq]

/-- Span of the prescribed orbital distributions in one part. -/
def orbitalSpan (p : ζ.Part S) (L : Set (ζ.OrbitalClass S)) :=
  Submodule.span ℂ {v | ∃ a ∈ L, (D.orbital a).1 = p ∧ D.invariant (D.orbital a) = v}

theorem mem_orbitalSpan (p : ζ.Part S) (L : Set (ζ.OrbitalClass S)) (v : D.U p) :
    v.val ∈ D.orbitalSpan p L ↔ ∀ i, (D.A p).repr v i ≠ 0 → (⟨p,i⟩ : D.Γ) ∈ D.orbital '' L := by
  let s : Set (D.gamma p) := {i | (⟨p,i⟩ : D.Γ) ∈ D.orbital '' L}
  have he : D.orbitalSpan p L = Submodule.span ℂ (D.partForm p '' s) := by
    unfold orbitalSpan
    congr 1
    ext f
    constructor
    · rintro ⟨a, ha, hp, rfl⟩
      subst p
      exact ⟨(D.orbital a).2, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨i, ⟨a, ha, he⟩, rfl⟩
      exact ⟨a, ha, congrArg Sigma.fst he, congrArg D.invariant he⟩
  rw [he]
  exact D.partForm_span_iff p s v

namespace Block

variable {D} (B : ∀ p c, D.Block p c)

theorem assemble_blockSpace (p : ζ.Part S) (c : ζ.SS S) :
    (assemble B).blockSpace p c = D.blockSpace p c := by
  rw [blockSpace, assemble_range, (B p c).span]

theorem assemble_overClasses (p : ζ.Part S) (L : Set (ζ.SS S)) :
    (assemble B).overClasses p L = D.overClasses p L := by
  simp only [overClasses, assemble_blockSpace]

theorem assemble_orbitalSpan (p : ζ.Part S) (L : Set (ζ.OrbitalClass S)) :
    (assemble B).orbitalSpan p L = D.orbitalSpan p L := by
  simp only [orbitalSpan, assemble_orbital]
  rfl

theorem assemble_semisimplePart (d : D.ΔE) :
    (assemble B).semisimplePart d = D.semisimplePart d := by
  have he (Y : Set (G.Points S)) : (assemble B).semisimplePart d ⊆ Y ↔
      D.semisimplePart d ⊆ Y := by
    rw [semisimplePart_subset, semisimplePart_subset, assemble_overClasses]
    exact Iff.rfl
  exact Set.Subset.antisymm ((he _).mpr Set.Subset.rfl) ((he _).mp Set.Subset.rfl)

theorem assemble_admissibleΔE (d : D.ΔE) :
    (assemble B).admissibleΔE d ↔ D.admissibleΔE d := by
  rw [admissibleΔE, admissibleΔE, assemble_semisimplePart]

end Block
end DistributionBasis

namespace Descent

open DistributionBasis.Block

variable (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {V : GeometricTests χ S} {A : DistributionBasis χ S V} (B : ∀ p c, A.Block p c)

theorem assemble_centralΔE (d : A.ΔE) : CentralΔE q (assemble B) d ↔ CentralΔE q A d := by
  let L : Set (χ.SS S) := {c | (quotientClass q c).Central}
  change (∀ g ∈ ((assemble B).transfer d).support, (assemble B).semisimple g ∈ L) ↔
    (∀ g ∈ (A.transfer d).support, A.semisimple g ∈ L)
  erw [← (assemble B).transfer_overClasses d L, ← A.transfer_overClasses d L, assemble_overClasses]
  exact Iff.rfl

end Descent
end Langlands.Stabilization.Geometric
