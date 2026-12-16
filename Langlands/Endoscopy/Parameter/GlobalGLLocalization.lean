import Langlands.Endoscopy.Parameter.GlobalGLStatement

/-! # Conjugate duality and localization of formal GL parameters -/

namespace Langlands.Endoscopy.Parameter.GlobalGL

universe u v

variable (A : CuspidalData.{u})

theorem dualBlock_involutive : Function.Involutive (dualBlock A) := by
  intro b
  simp only [dualBlock, A.involutive b.m b.label]

theorem dual_dual (s : FormalSum A.Class) : dual A (dual A s) = s := by
  rw [dual, dual, Multiset.map_map, (dualBlock_involutive A).comp_self, Multiset.map_id]

theorem degree_dual (s : FormalSum A.Class) : degree (dual A s) = degree s := by
  unfold degree dual
  rw [Multiset.map_map]
  rfl

/-- The occurrences contributing to the count of `b` in the dual are exactly those
of its dual block in the original sum. -/
theorem multiplicity_dual (s : FormalSum A.Class) (b : Block A.Class) :
    multiplicity (dual A s) b = multiplicity s (dualBlock A b) := by
  classical
  have h := Multiset.count_map_eq_count' (dualBlock A) s (dualBlock_involutive A).injective
    (dualBlock A b)
  rw [dualBlock_involutive A b] at h
  exact h

theorem selfDual_iff_multiplicity (s : FormalSum A.Class) :
    SelfDual A s ↔ ∀ b, multiplicity s (dualBlock A b) = multiplicity s b := by
  classical
  rw [SelfDual, Multiset.ext]
  change (∀ b, multiplicity (dual A s) b = multiplicity s b) ↔ _
  simp only [multiplicity_dual]

variable {A} {k : LocalKind} {W : Type v} [Group W] [TopologicalSpace W]

theorem degree_localize (f : Components A k W) (s : FormalSum A.Class) :
    degree (localize f s) = degree s := by
  unfold degree localize
  rw [Multiset.map_map]
  rfl

open scoped Classical in
/-- Localization counts the whole fibre, including repetitions and coincident images. -/
theorem multiplicity_localize (f : Components A k W) (s : FormalSum A.Class)
    (c : Block (LocalLabel k W)) :
    multiplicity (localize f s) c =
      (s.filter fun b => c = ⟨b.m, f b.m b.label, b.n⟩).card := by
  unfold multiplicity localize
  rw [Multiset.count_map]

/-- Match the two local images of each occurrence, applying duality before the
second localization. The component maps may belong to different places. -/
theorem Compatible.dualSums {D : ConjugationData W} {f g : Components A k W}
    (h : Compatible D f g) (s : FormalSum A.Class) :
    DualSums D (localize f s) (localize g (dual A s)) := by
  unfold DualSums localize dual
  rw [Multiset.map_map, Multiset.rel_map]
  apply Multiset.rel_refl_of_refl_on
  intro b _
  exact ⟨b.m, b.n, f b.m b.label, g b.m (A.dual b.m b.label), rfl, rfl, h b.m b.label⟩

/-- Conjugate duality preserves total degree and exchanges the two local components
at a split place. -/
theorem localization : LocalizationStatement.{u,v} := by
  intro A s
  refine ⟨dual_dual A s, degree_dual A s, selfDual_iff_multiplicity A s, ?_⟩
  intro k W _ _ f
  refine ⟨degree_localize f s, fun _ h => h.dualSums s, ?_⟩
  intro g
  exact ⟨degree_localize f s, degree_localize g s,
    fun hfg hgf => ⟨hgf.dualSums s, hfg.dualSums s⟩⟩

end Langlands.Endoscopy.Parameter.GlobalGL
