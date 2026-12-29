import Langlands.Endoscopy.Weighted.LeadingChambersLabels
import Langlands.Endoscopy.Weighted.LeadingChambersWeyl
import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction
import Langlands.Endoscopy.Weighted.FacetChamberSigns

/-! # Common root lists for faces and descent sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Classical
open scoped RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

namespace EmbeddedChambers

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- A point for each face, keeping even the default values inside the flat. -/
theorem exists_face_points (R : Finset E) (b : Submodule ℝ E) :
    ∃ q : Finset E → E, (∀ Q, q Q ∈ b) ∧ ∀ Q ∈ faces R b, posSet R (q Q) = Q := by
  have key (Q : Finset E) : ∃ x ∈ b, Q ∈ faces R b → posSet R x = Q := by
    by_cases h : Q ∈ faces R b
    · obtain ⟨x, hx, rfl⟩ := mem_faces_iff.mp h
      exact ⟨x, hx, fun _ => rfl⟩
    · exact ⟨0, b.zero_mem, fun h' => (h h').elim⟩
  exact ⟨fun Q => (key Q).choose, fun Q => (key Q).choose_spec.1,
    fun Q => (key Q).choose_spec.2⟩

/-- The signs in a descent section on the padded flat are realized at the image of a point
of the original flat. This includes the empty section when the affine intersection is empty. -/
theorem exists_section_point (f : E →ₗᵢ[ℝ] E') (a : Submodule ℝ E) (R : Finset E')
    (hr : ∀ r ∈ R, r ∈ LinearMap.range f.toLinearMap) {b : Submodule ℝ E'}
    (hb : b ≤ a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ)
    {ξ : E'} (hξ : ξ ∈ a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ)
    (z L : Submodule ℝ E') :
    ∃ y ∈ a, posSet R (f y) = descentSection R b z ξ L := by
  unfold descentSection
  split
  next h =>
    have hp := h.choose_spec.2.1
    have hm := (a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ).add_mem (hb hp) hξ
    rw [sub_add_cancel] at hm
    obtain ⟨_, ⟨y, hy, rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp hm
    refine ⟨y, hy, ?_⟩
    rw [← he]
    ext r
    rw [mem_posSet, mem_posSet]
    exact and_congr_right fun h => by
      rw [inner_add_right, show ⟪r, w⟫ = 0 from hw r (hr r h), add_zero]
      rfl
  next =>
    refine ⟨0, a.zero_mem, ?_⟩
    ext r
    simp [mem_posSet]

end EmbeddedChambers

namespace Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

universe i x y r w
variable {D : BasedDatum.{i,x,y}} {R S T : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k} {u : Transport T k}

/-- The embedding, root sets and covering property of the chamber labels, independent of
the local field. -/
structure ChamberEmbedding (t : Transport R k) (S : Set D.I) (u : Transport T k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) where
  emb : u.flat e ∅ →ₗᵢ[ℝ] t.flat e ∅
  fixes : FixesFlat t S u e emb
  sub : T ⊆ R
  levi : S ⊆ R
  roots : IsRootSet (t.rootVectors e R)
  rootsH : IsRootSet (u.rootVectors e T)
  cover : ∀ r ∈ u.rootVectors e T, ∃ s ∈ t.rootVectors e R, ∀ x : u.flat e ∅,
    ⟪s, emb x⟫ = ⟪r, x⟫

namespace ChamberEmbedding

/-- Each nonzero restricted root is labelled by the restriction of its Weyl transform. -/
def ofWeyl {s : Transport R k} (hT : T ⊆ R) (hs : s.Restricts u hT)
    (hts : ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S)
    (hSR : S ⊆ R) (ht : t.Invariant e) (hR : IsRootSet (t.rootVectors e R))
    (hU : IsRootSet (u.rootVectors e T)) {a : D.X ≃ₗ[ℤ] D.X} (haS : a ∈ leviWeyl D S)
    (hmaps : ∀ v ∈ u.flat e ∅, latticeAct e a v ∈ t.flat e ∅)
    (hr : ∀ j ∈ T, ∃ j' ∈ R, a (D.datum.root j) = D.datum.root j') :
    ChamberEmbedding t S u e where
  emb := weylEmbedding ht (leviWeyl_mono hSR haS) hmaps
  fixes := fixesFlat_weylEmbedding hT hs hts hSR ht haS hmaps
  sub := hT
  levi := hSR
  roots := hR
  rootsH := hU
  cover := by
    intro r hr₀
    obtain ⟨hne, j, hj, rfl⟩ := (u.mem_rootVectors e).mp hr₀
    obtain ⟨j', hj', he⟩ := hr j hj
    have h := inner_rootVector_weylEmbedding ht (leviWeyl_mono hSR haS) hmaps he
    refine ⟨_, (t.mem_rootVectors e).mpr ⟨?_, j', hj', rfl⟩, h⟩
    intro hz
    have hu := h (u.rootVector e j)
    rw [hz, inner_zero_left] at hu
    exact hne (inner_self_eq_zero.mp hu.symm)

variable (M : ChamberEmbedding t S u e)

/-- A root of the smaller apartment belongs to the partner if some label belongs to the
ambient chamber. This construction also applies to faces. -/
def partnerRoots (Q : Finset (t.flat e ∅)) :=
  (u.rootVectors e T).filter fun r => ∃ s ∈ Q, ∀ x : u.flat e ∅, ⟪s, M.emb x⟫ = ⟪r, x⟫

theorem partnerRoots_mono {Q P : Finset (t.flat e ∅)} (h : Q ⊆ P) :
    M.partnerRoots Q ⊆ M.partnerRoots P := by
  intro r hr
  obtain ⟨hr, s, hs, he⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hr, s, h hs, he⟩

theorem partnerRoots_posSet (y : u.flat e ∅) :
    M.partnerRoots (posSet (t.rootVectors e R) (M.emb y)) = posSet (u.rootVectors e T) y := by
  ext r
  constructor
  · intro hr
    obtain ⟨hr, s, hs, he⟩ := Finset.mem_filter.mp hr
    exact mem_posSet.mpr ⟨hr, he y ▸ (mem_posSet.mp hs).2⟩
  · intro hr
    obtain ⟨hr, hp⟩ := mem_posSet.mp hr
    obtain ⟨s, hs, he⟩ := M.cover r hr
    exact Finset.mem_filter.mpr ⟨hr, s, mem_posSet.mpr ⟨hs, (he y).symm ▸ hp⟩, he⟩

theorem preimage {x : t.flat e ∅} (hx : x ∈ t.inside e S) :
    ∃ y ∈ u.inside e (S ∩ T), x.val = y.val ∧ M.emb y = x := by
  obtain ⟨y, he, hy⟩ := M.fixes ⟨x.val, hx⟩
  exact ⟨⟨y.val, u.flat_anti e (Set.empty_subset _) y.property⟩, y.property, he.symm, hy⟩

/-- Actual embedded roots, used for descent. -/
def image : Finset (t.flat e ∅) := (u.rootVectors e T).map ⟨M.emb, M.emb.injective⟩

theorem image_partnerRoots {x : t.flat e ∅} (hx : x ∈ t.inside e S) :
    (M.partnerRoots (posSet (t.rootVectors e R) x)).map ⟨M.emb, M.emb.injective⟩ =
      posSet M.image x := by
  obtain ⟨y, -, -, rfl⟩ := M.preimage hx
  rw [M.partnerRoots_posSet, image, EmbeddedChambers.posSet_map]

/-- The embedded Levi flat with all perpendicular directions. -/
def padded : Submodule ℝ (t.flat e ∅) :=
  (u.inside e (S ∩ T)).map M.emb.toLinearMap ⊔ (LinearMap.range M.emb.toLinearMap)ᗮ

/-- A point in the ambient flat for each face, with a default for other indices. -/
def point (_M : ChamberEmbedding t S u e) : Finset (t.flat e ∅) → t.flat e ∅ :=
  (EmbeddedChambers.exists_face_points (t.rootVectors e R) (t.inside e S)).choose

theorem point_mem (Q : Finset (t.flat e ∅)) : M.point Q ∈ t.inside e S :=
  (EmbeddedChambers.exists_face_points (t.rootVectors e R) (t.inside e S)).choose_spec.1 Q

theorem posSet_point {Q : Finset (t.flat e ∅)}
    (hQ : Q ∈ faces (t.rootVectors e R) (t.inside e S)) :
    posSet (t.rootVectors e R) (M.point Q) = Q :=
  (EmbeddedChambers.exists_face_points (t.rootVectors e R) (t.inside e S)).choose_spec.2 Q hQ

theorem le_padded : t.inside e S ≤ M.padded := M.fixes.inside_le.trans le_sup_left

def face (Q : Finset (t.flat e ∅)) := posSet M.image (M.point Q)

def offset (Q : Finset (t.flat e ∅)) :=
  (WeightProjection.exists_transverseOffset (leviRoots M.image (M.face Q)) M.le_padded).choose

def sectionRoots (Q : Finset (t.flat e ∅)) (L : Submodule ℝ (t.flat e ∅)) :=
  descentSection (leviRoots M.image (M.face Q)) (t.inside e S)
    (centralSpace (leviRoots (t.rootVectors e R) Q)) (M.offset Q) L

/-- In the smaller apartment choose a representative for the signs of the section. -/
theorem exists_section (Q : Finset (t.flat e ∅)) (L : Submodule ℝ (t.flat e ∅)) :
    ∃ y ∈ u.inside e (S ∩ T), posSet (leviRoots M.image (M.face Q)) (M.emb y) =
      M.sectionRoots Q L := by
  have hξ : M.offset Q ∈ M.padded :=
    (WeightProjection.exists_transverseOffset (leviRoots M.image (M.face Q)) M.le_padded).choose_spec.1.1
  refine EmbeddedChambers.exists_section_point M.emb _ _ ?_ M.le_padded hξ _ L
  intro r hr
  have hm : r ∈ M.image :=
    ((mem_leviRoots_posSet (M.rootsH.map_isometry M.emb) (q := M.point Q)).mp hr).1
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hm
  exact ⟨v, rfl⟩

def sectionPoint (Q : Finset (t.flat e ∅)) (L : Submodule ℝ (t.flat e ∅)) :=
  (M.exists_section Q L).choose

def ambientLevi (Q : Finset (t.flat e ∅)) :=
  {i ∈ R | e (M.point Q).val (ratMap D.X (D.datum.root i)) = 0}

def ambientRoots (Q : Finset (t.flat e ∅)) :=
  {i ∈ R | 0 ≤ e (M.point Q).val (ratMap D.X (D.datum.root i))}

/-- The common fan with refinement lists computed inside each centralizer Levi. -/
def fan : LeadingFan t S u e :=
  LeadingFan.ofEmbedding M.emb M.fixes M.sub M.levi M.roots M.rootsH
    (rootLabels M.emb (t.rootVectors e R) (u.rootVectors e T)) (rootLabels_subset _ _ _)
    M.point (fun Q hQ => ⟨M.point_mem Q, M.posSet_point hQ⟩)
    (fun Q L => faceLevi u e (M.ambientLevi Q ∩ T) (M.sectionPoint Q L))
    (fun Q L => faceRoots u e (M.ambientLevi Q ∩ T) (M.ambientRoots Q ∩ T) (M.sectionPoint Q L))
    (by
      intro Q _ L _
      refine ⟨fun _ h => h.1, ?_⟩
      rintro i (h | ⟨⟨⟨hi, hz⟩, hiT⟩, _⟩)
      · exact h.1
      · exact ⟨⟨hi, hz.ge⟩, hiT⟩)

end ChamberEmbedding
end Facet
end Langlands.Endoscopy.Weighted
