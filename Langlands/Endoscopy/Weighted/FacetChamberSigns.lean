import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # Positive root vectors of points of the fixed apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard GMFamily
open scoped RealInnerProductSpace

universe i x y r v

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Transport

variable (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Opposite roots have opposite root vectors. -/
theorem rootVector_neg {a b : D.I} (h : D.datum.root b = -D.datum.root a) :
    t.rootVector e b = -t.rootVector e a := by
  refine ext_inner_right ℝ fun z => ?_
  rw [inner_rootVector, inner_neg_left, inner_rootVector, h, map_neg, map_neg]

/-- The root vectors of a set of roots positive at a point are the root vectors of the roots
whose root vector is positive there. -/
theorem posSet_rootVectors (Q : Set D.I) (μ : t.flat e ∅) :
    posSet (t.rootVectors e Q) μ =
      t.rootVectors e {a | a ∈ Q ∧ 0 < ⟪t.rootVector e a, μ⟫} := by
  ext α
  rw [mem_posSet_iff, t.mem_rootVectors, t.mem_rootVectors]
  constructor
  · rintro ⟨⟨hα, a, ha, rfl⟩, hpos⟩
    exact ⟨hα, a, ⟨ha, hpos⟩, rfl⟩
  · rintro ⟨hα, a, ⟨ha, hpos⟩, rfl⟩
    exact ⟨⟨hα, a, ha, rfl⟩, hpos⟩

/-- A point of the fixed apartment lies in the central flat of `S` exactly when the root vectors
of `S` are orthogonal to it. -/
theorem mem_inside_iff (S : Set D.I) (μ : t.flat e ∅) :
    μ ∈ t.inside e S ↔ ∀ a ∈ S, ⟪t.rootVector e a, μ⟫ = 0 := by
  change μ.val ∈ t.flat e S ↔ _
  constructor
  · intro h a ha
    rw [inner_rootVector]
    exact h.1 _ ⟨a, ha, rfl⟩
  · intro h
    refine ⟨?_, μ.property.2⟩
    rintro _ ⟨a, ha, rfl⟩
    have := h a ha
    rwa [inner_rootVector] at this

/-- A point of the central flat of `S` at which only the root vectors of `S` vanish is regular. -/
theorem isRegular_of_inner_eq_zero {S : Set D.I} {μ : t.flat e ∅} (hμ : μ ∈ t.inside e S)
    (hz : ∀ a ∈ R, ⟪t.rootVector e a, μ⟫ = 0 → a ∈ S) :
    IsRegular (t.rootVectors e R) (t.inside e S) μ := by
  refine ⟨hμ, fun α hα hres h0 => hres ?_⟩
  obtain ⟨-, a, ha, rfl⟩ := (t.mem_rootVectors e).mp hα
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  exact fun z hz' => (t.mem_inside_iff e S z).mp hz' a (hz a ha h0)

/-- The root vectors positive at a regular point of the central flat form a chamber. -/
theorem posSet_mem_parabolics {S : Set D.I} {μ : t.flat e ∅} (hμ : μ ∈ t.inside e S)
    (hz : ∀ a ∈ R, ⟪t.rootVector e a, μ⟫ = 0 → a ∈ S) :
    posSet (t.rootVectors e R) μ ∈ parabolics (t.rootVectors e R) (t.inside e S) :=
  mem_parabolics_iff.mpr ⟨μ, t.isRegular_of_inner_eq_zero e hμ hz, rfl⟩

/-- The root vectors positive at a point of the central flat form a face. -/
theorem posSet_mem_faces {S : Set D.I} {μ : t.flat e ∅} (hμ : μ ∈ t.inside e S) :
    posSet (t.rootVectors e R) μ ∈ faces (t.rootVectors e R) (t.inside e S) :=
  mem_faces_iff.mpr ⟨μ, hμ, rfl⟩

variable {t e}

/-- If the roots are stable under negation, the Levi root vectors of the face of a point are the
root vectors of the roots vanishing there. -/
theorem leviRoots_posSet (hneg : ∀ a ∈ R, ∃ b ∈ R, D.datum.root b = -D.datum.root a)
    (μ : t.flat e ∅) :
    leviRoots (t.rootVectors e R) (posSet (t.rootVectors e R) μ) =
      t.rootVectors e {a | a ∈ R ∧ ⟪t.rootVector e a, μ⟫ = 0} := by
  have hn : ∀ α ∈ t.rootVectors e R, -α ∈ t.rootVectors e R := by
    intro α hα
    obtain ⟨hα0, a, ha, rfl⟩ := (t.mem_rootVectors e).mp hα
    obtain ⟨b, hb, he⟩ := hneg a ha
    exact (t.mem_rootVectors e).mpr ⟨neg_ne_zero.mpr hα0, b, hb, t.rootVector_neg e he⟩
  have hlevi : ∀ α, α ∈ leviRoots (t.rootVectors e R) (posSet (t.rootVectors e R) μ) ↔
      α ∈ t.rootVectors e R ∧ ⟪α, μ⟫ = 0 := by
    intro α
    simp only [leviRoots, Finset.mem_filter, mem_posSet, inner_neg_left]
    constructor
    · rintro ⟨hr, hp, hn'⟩
      exact ⟨hr, le_antisymm (not_lt.mp fun h => hp ⟨hr, h⟩)
        (neg_nonpos.mp (not_lt.mp fun h => hn' ⟨hn α hr, h⟩))⟩
    · rintro ⟨hr, h0⟩
      exact ⟨hr, fun h => (lt_irrefl _ (h0 ▸ h.2)), fun h => by
        rw [h0, neg_zero] at h
        exact lt_irrefl _ h.2⟩
  ext α
  rw [hlevi, t.mem_rootVectors, t.mem_rootVectors]
  constructor
  · rintro ⟨⟨hα, a, ha, rfl⟩, h0⟩
    exact ⟨hα, a, ⟨ha, h0⟩, rfl⟩
  · rintro ⟨hα, a, ⟨ha, h0⟩, rfl⟩
    exact ⟨⟨hα, a, ha, rfl⟩, h0⟩

/-- If the roots are stable under negation, inclusion of positive root vectors is reverse
inclusion of the roots of nonnegative inner product. -/
theorem posSet_subset_iff (hneg : ∀ a ∈ R, ∃ b ∈ R, D.datum.root b = -D.datum.root a)
    (μ μ' : t.flat e ∅) :
    posSet (t.rootVectors e R) μ' ⊆ posSet (t.rootVectors e R) μ ↔
      ∀ a ∈ R, 0 ≤ ⟪t.rootVector e a, μ⟫ → 0 ≤ ⟪t.rootVector e a, μ'⟫ := by
  constructor
  · intro h a ha hμ
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb, he⟩ := hneg a ha
    have hv := t.rootVector_neg e he
    have hpos : 0 < ⟪t.rootVector e b, μ'⟫ := by rw [hv, inner_neg_left]; linarith
    have hmem : t.rootVector e b ∈ posSet (t.rootVectors e R) μ' := by
      refine mem_posSet_iff.mpr ⟨(t.mem_rootVectors e).mpr ⟨?_, b, hb, rfl⟩, hpos⟩
      intro h0
      rw [h0, inner_zero_left] at hpos
      exact lt_irrefl _ hpos
    have := (mem_posSet_iff.mp (h hmem)).2
    rw [hv, inner_neg_left] at this
    linarith
  · intro h α hα
    obtain ⟨hmem, hpos⟩ := mem_posSet_iff.mp hα
    refine mem_posSet_iff.mpr ⟨hmem, ?_⟩
    obtain ⟨-, a, ha, rfl⟩ := (t.mem_rootVectors e).mp hmem
    by_contra hle
    push Not at hle
    obtain ⟨b, hb, he⟩ := hneg a ha
    have hv := t.rootVector_neg e he
    have h' := h b hb (by rw [hv, inner_neg_left]; linarith)
    rw [hv, inner_neg_left] at h'
    linarith

variable (t e)

/-- The point of the fixed apartment given by an integral pairing of the characters whose real
cocharacter lies in the fixed apartment. -/
def flatDirection {w : D.X →ₗ[ℤ] ℤ} (hw : e.symm (realDirection w) ∈ t.flat e ∅) :
    t.flat e ∅ :=
  ⟨e.symm (realDirection w), hw⟩

/-- The inner product of a root vector with the point of an integral pairing is the value of the
pairing on the root. -/
@[simp]
theorem inner_flatDirection {w : D.X →ₗ[ℤ] ℤ} (hw : e.symm (realDirection w) ∈ t.flat e ∅)
    (a : D.I) : ⟪t.rootVector e a, t.flatDirection e hw⟫ = (w (D.datum.root a) : ℝ) :=
  inner_rootVector_realDirection t e hw a

/-- The root vectors positive at the point of an integral pairing are those of the roots on which
the pairing is positive. -/
theorem posSet_flatDirection {w : D.X →ₗ[ℤ] ℤ} (hw : e.symm (realDirection w) ∈ t.flat e ∅)
    (Q : Set D.I) :
    posSet (t.rootVectors e Q) (t.flatDirection e hw) =
      t.rootVectors e {a | a ∈ Q ∧ 0 < w (D.datum.root a)} := by
  rw [t.posSet_rootVectors e Q]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, inner_flatDirection, Int.cast_pos]

variable {t e}

/-- If the roots are stable under negation, the Levi root vectors of the face of an integral
pairing are the root vectors of the roots on which the pairing vanishes. -/
theorem leviRoots_posSet_flatDirection
    (hneg : ∀ a ∈ R, ∃ b ∈ R, D.datum.root b = -D.datum.root a) {w : D.X →ₗ[ℤ] ℤ}
    (hw : e.symm (realDirection w) ∈ t.flat e ∅) :
    leviRoots (t.rootVectors e R) (posSet (t.rootVectors e R) (t.flatDirection e hw)) =
      t.rootVectors e {a | a ∈ R ∧ w (D.datum.root a) = 0} := by
  rw [leviRoots_posSet hneg]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, inner_flatDirection, Int.cast_eq_zero]

/-- If the roots are stable under negation, inclusion of the positive root vectors of two integral
pairings is reverse inclusion of the roots on which they are nonnegative. -/
theorem posSet_flatDirection_subset_iff
    (hneg : ∀ a ∈ R, ∃ b ∈ R, D.datum.root b = -D.datum.root a) {w w' : D.X →ₗ[ℤ] ℤ}
    (hw : e.symm (realDirection w) ∈ t.flat e ∅) (hw' : e.symm (realDirection w') ∈ t.flat e ∅) :
    posSet (t.rootVectors e R) (t.flatDirection e hw') ⊆
        posSet (t.rootVectors e R) (t.flatDirection e hw) ↔
      ∀ a ∈ R, 0 ≤ w (D.datum.root a) → 0 ≤ w' (D.datum.root a) := by
  rw [posSet_subset_iff hneg]
  simp only [inner_flatDirection]
  exact forall₂_congr fun a _ => imp_congr Int.cast_nonneg_iff Int.cast_nonneg_iff

end Transport

end Langlands.Endoscopy.Weighted.Facet
