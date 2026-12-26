import Langlands.Endoscopy.Weighted.LeadingChambers
import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # The common arrangement from an embedding of apartments

Root sets and Levi spaces under linear isometries, and the construction of a `LeadingFan` from an
isometric embedding of the fixed apartment of the centralizer which is the identity on the flat
of `S` (Waldspurger 2009, §6.8). -/

noncomputable section
namespace Langlands.GMFamily

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- The image of a root set under a linear isometry is a root set. -/
theorem IsRootSet.map_isometry (f : E →ₗᵢ[ℝ] E') {R : Finset E} (hR : IsRootSet R) :
    IsRootSet (R.map ⟨f, f.injective⟩) := by
  obtain ⟨h0, h1, h2⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x hx hfx
    have : x = 0 := f.injective (by simpa using hfx)
    exact h0 (this ▸ hx)
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    refine ⟨β - (2 * ⟪β, α⟫ / ⟪α, α⟫) • α, h1 α hα β hβ, ?_⟩
    simp [LinearIsometry.inner_map_map]
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    simpa [LinearIsometry.inner_map_map] using h2 α hα β hβ

variable [FiniteDimensional ℝ E']

/-- The Levi space of the image of a root set under a linear isometry is the image of the Levi
space plus the orthogonal complement of the range. -/
theorem leviSpaceOf_map_isometry (f : E →ₗᵢ[ℝ] E') (R : Finset E) (h₀ : E) :
    leviSpaceOf (R.map ⟨f, f.injective⟩) (f h₀) =
      (leviSpaceOf R h₀).map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ := by
  set K := LinearMap.range f.toLinearMap
  have key : ∀ x : E', ∃ y : E, ∃ z ∈ Kᗮ, x = f y + z := by
    intro x
    obtain ⟨y, hy⟩ := (K.orthogonalProjectionOnto x).2
    refine ⟨y, x - K.starProjection x, K.sub_starProjection_mem_orthogonal x, ?_⟩
    have : f y = K.starProjection x := hy
    rw [this]; abel
  have hz : ∀ z ∈ Kᗮ, ∀ v : E, ⟪f v, z⟫ = 0 := fun z hz v =>
    (Submodule.mem_orthogonal K z).mp hz _ ⟨v, rfl⟩
  ext x
  obtain ⟨y, z, hzK, rfl⟩ := key x
  rw [mem_leviSpaceOf_iff, Submodule.mem_sup]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, LinearIsometry.inner_map_map, inner_add_right, hz z hzK, add_zero]
  constructor
  · intro h
    exact ⟨f y, ⟨y, mem_leviSpaceOf_iff.mpr h, rfl⟩, z, hzK, rfl⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, z', hz', hsum⟩ α hα hα0
    have hy : y = y' := by
      have hsum' : f y' + z' = f y + z := hsum
      have h1 : f y - f y' = z' - z := by
        rw [sub_eq_sub_iff_add_eq_add, ← hsum']; abel
      have h2 : f y - f y' ∈ K ⊓ Kᗮ := ⟨⟨y - y', by simp⟩, h1 ▸ Kᗮ.sub_mem hz' hzK⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h2
      exact f.injective h2
    rw [hy]
    exact mem_leviSpaceOf_iff.mp hy' α hα hα0

/-- The image of a Levi space under a linear isometry, padded by the orthogonal complement of the
range, is a Levi space of the image root set. -/
theorem IsLeviSpace.map_isometry (f : E →ₗᵢ[ℝ] E') {R : Finset E} {a : Submodule ℝ E}
    (ha : IsLeviSpace R a) :
    IsLeviSpace (R.map ⟨f, f.injective⟩)
      (a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ) := by
  obtain ⟨h₀, rfl⟩ := ha
  exact ⟨f h₀, (leviSpaceOf_map_isometry f R h₀).symm⟩

omit [FiniteDimensional ℝ E'] in
/-- The centre of the Levi subgroup of a face of a Levi space lies in that Levi space. -/
theorem centralSpace_leviRoots_le {R : Finset E'} {b : Submodule ℝ E'} (hR : IsRootSet R)
    (hb : IsLeviSpace R b) {q : E'} (hq : q ∈ b) :
    centralSpace (leviRoots R (posSet R q)) ≤ b := by
  obtain ⟨h₀, rfl⟩ := hb
  intro x hx
  rw [mem_centralSpace_iff] at hx
  rw [mem_leviSpaceOf_iff]
  intro α hα hα0
  exact hx α ((mem_leviRoots_posSet hR).mpr ⟨hα, mem_leviSpaceOf_iff.mp hq α hα hα0⟩)

omit [FiniteDimensional ℝ E'] in
/-- If every root of `R'` agrees on the Levi space `b` with some root of `R`, then at each point
`q` of `b` the centre of the face Levi of `R` lies in the centre of the face Levi of `R'`. -/
theorem centralSpace_leviRoots_le_of_agree {R R' : Finset E'} {b : Submodule ℝ E'}
    (hR : IsRootSet R) (hR' : IsRootSet R') (hb : IsLeviSpace R b)
    (agree : ∀ β ∈ R', (∀ x ∈ b, ⟪β, x⟫ = 0) ∨ ∃ α ∈ R, ∀ x ∈ b, ⟪β, x⟫ = ⟪α, x⟫)
    {q : E'} (hq : q ∈ b) :
    centralSpace (leviRoots R (posSet R q)) ≤ centralSpace (leviRoots R' (posSet R' q)) := by
  intro x hx
  have hxb : x ∈ b := centralSpace_leviRoots_le hR hb hq hx
  rw [mem_centralSpace_iff] at hx ⊢
  intro β hβ
  obtain ⟨hβR, hβq⟩ := (mem_leviRoots_posSet hR').mp hβ
  rcases agree β hβR with h0 | ⟨α, hα, hαb⟩
  · exact h0 x hxb
  rw [hαb x hxb]
  exact hx α ((mem_leviRoots_posSet hR).mpr ⟨hα, (hαb q hq) ▸ hβq⟩)

end Langlands.GMFamily

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard GMFamily
open scoped RealInnerProductSpace

universe i x y r w
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{i,x,y}} {R S T : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k} {u : Transport T k}

/-- An isometric embedding of the apartment of `u` into that of `t` which is the identity on the
flat of `S` in `t`. -/
def FixesFlat (t : Transport R k) (S : Set D.I) (u : Transport T k)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (emb : u.flat e ∅ →ₗᵢ[ℝ] t.flat e ∅) : Prop :=
  ∀ x : t.flat e S, ∃ y : u.flat e (S ∩ T),
    y.val = x.val ∧ emb ⟨y.val, u.flat_anti e (Set.empty_subset _) y.property⟩ =
      ⟨x.val, t.flat_anti e (Set.empty_subset _) x.property⟩

section Fixes

variable {emb : u.flat e ∅ →ₗᵢ[ℝ] t.flat e ∅}

omit [FiniteDimensional ℝ V] in
/-- Under an embedding fixing the flat of `S`, that flat lies in the image of the flat of
`S ∩ T`. -/
theorem FixesFlat.inside_le (h : FixesFlat t S u e emb) :
    t.inside e S ≤ (u.inside e (S ∩ T)).map emb.toLinearMap := by
  intro x hx
  obtain ⟨y, -, hy⟩ := h ⟨x.val, hx⟩
  exact ⟨⟨y.val, u.flat_anti e (Set.empty_subset _) y.property⟩, y.property, hy⟩

/-- Under an embedding fixing the flat of `S`, the image of a root vector of `u` and the root
vector of `t` of the same root agree on the flat of `S`. -/
theorem FixesFlat.inner_rootVector (h : FixesFlat t S u e emb) (j : D.I) {x : t.flat e ∅}
    (hx : x ∈ t.inside e S) : ⟪emb (u.rootVector e j), x⟫ = ⟪t.rootVector e j, x⟫ := by
  obtain ⟨y, hyx, hy⟩ := h ⟨x.val, hx⟩
  have hx' : emb ⟨y.val, u.flat_anti e (Set.empty_subset _) y.property⟩ = x := hy
  rw [← hx', LinearIsometry.inner_map_map, Transport.inner_rootVector, hx',
    Transport.inner_rootVector]
  exact congrArg (fun v => e v (ratMap D.X (D.datum.root j))) hyx

/-- Under an embedding fixing the flat of `S`, at each point of that flat the centre of the face
Levi of the roots of `t` lies in the centre of the face Levi of the embedded roots of `u`. -/
theorem FixesFlat.centralSpace_le (h : FixesFlat t S u e emb) (hT : T ⊆ R)
    (hR : IsRootSet (t.rootVectors e R))
    (hRH : IsRootSet ((u.rootVectors e T).map ⟨emb, emb.injective⟩))
    (hb : IsLeviSpace (t.rootVectors e R) (t.inside e S)) {q : t.flat e ∅}
    (hq : q ∈ t.inside e S) :
    centralSpace (leviRoots (t.rootVectors e R) (posSet (t.rootVectors e R) q)) ≤
      centralSpace (leviRoots ((u.rootVectors e T).map ⟨emb, emb.injective⟩)
        (posSet ((u.rootVectors e T).map ⟨emb, emb.injective⟩) q)) := by
  refine centralSpace_leviRoots_le_of_agree hR hRH hb ?_ hq
  intro β hβ
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hβ
  obtain ⟨γ, hγ, rfl⟩ := hβ
  obtain ⟨-, j, hj, rfl⟩ := (u.mem_rootVectors e).mp hγ
  by_cases h0 : t.rootVector e j = 0
  · left
    intro x hx
    rw [h.inner_rootVector j hx, h0, inner_zero_left]
  · right
    exact ⟨t.rootVector e j, (t.mem_rootVectors e).mpr ⟨h0, j, hT hj, rfl⟩,
      fun x hx => h.inner_rootVector j hx⟩

end Fixes

/-- The common arrangement determined by an embedding fixing the flat of `S`, together with the
auxiliary labels, a point of each face and the refinement roots. All Euclidean fields are
derived; `ξ` is a transverse offset chosen for each face. -/
def LeadingFan.ofEmbedding (emb : u.flat e ∅ →ₗᵢ[ℝ] t.flat e ∅) (h : FixesFlat t S u e emb)
    (hT : T ⊆ R) (hS : S ⊆ R) (hR' : IsRootSet (t.rootVectors e R))
    (hRu : IsRootSet (u.rootVectors e T))
    (R₀ : Finset (t.flat e ∅)) (labels : R₀ ⊆ t.rootVectors e R)
    (q : Finset (t.flat e ∅) → t.flat e ∅)
    (hq : ∀ Q ∈ faces (t.rootVectors e R) (t.inside e S),
      q Q ∈ t.inside e S ∧ posSet (t.rootVectors e R) (q Q) = Q)
    (Tl ql : Finset (t.flat e ∅) → Submodule ℝ (t.flat e ∅) → Set D.I)
    (sub : ∀ Q ∈ faces (t.rootVectors e R) (t.inside e S), ∀ L,
      dDescent (t.inside e S) (centralSpace (leviRoots (t.rootVectors e R) Q))
        ((u.inside e (S ∩ T)).map emb.toLinearMap ⊔ (LinearMap.range emb.toLinearMap)ᗮ) L ≠ 0 →
      Tl Q L ⊆ {i ∈ R | e (q Q).val (ratMap D.X (D.datum.root i)) = 0} ∩ T ∧
        ql Q L ⊆ {i ∈ R | 0 ≤ e (q Q).val (ratMap D.X (D.datum.root i))} ∩ T) :
    LeadingFan t S u e where
  embedding := emb
  fixes := h
  r := t.rootVectors e R
  roots := rfl
  b := t.inside e S
  flat := rfl
  RH := (u.rootVectors e T).map ⟨emb, emb.injective⟩
  image := rfl
  a := (u.inside e (S ∩ T)).map emb.toLinearMap
  center := rfl
  aH := (u.inside e (S ∩ T)).map emb.toLinearMap ⊔ (LinearMap.range emb.toLinearMap)ᗮ
  padded := rfl
  R₀ := R₀
  labels := labels
  hR' := hR'
  hb := t.isLeviSpace_inside e hS
  hR := hRu.map_isometry emb
  ha := (u.isLeviSpace_inside e Set.inter_subset_right).map_isometry emb
  hba := h.inside_le.trans le_sup_left
  q := q
  hq := hq
  hz := fun Q hQ => by
    obtain ⟨hqb, hQq⟩ := hq Q hQ
    have := h.centralSpace_le hT hR' (hRu.map_isometry emb) (t.isLeviSpace_inside e hS) hqb
    rwa [hQq] at this
  ξ := fun Q => (WeightProjection.exists_transverseOffset
    (leviRoots ((u.rootVectors e T).map ⟨emb, emb.injective⟩)
      (posSet ((u.rootVectors e T).map ⟨emb, emb.injective⟩) (q Q)))
    (h.inside_le.trans le_sup_left)).choose
  hξ := fun _ _ =>
    (WeightProjection.exists_transverseOffset _ (h.inside_le.trans le_sup_left)).choose_spec
  Tg := fun Q => {i ∈ R | e (q Q).val (ratMap D.X (D.datum.root i)) = 0}
  pg := fun Q => {i ∈ R | 0 ≤ e (q Q).val (ratMap D.X (D.datum.root i))}
  hTg := fun _ _ => rfl
  hpg := fun _ _ => rfl
  Tl := Tl
  ql := ql
  sub := sub

end Langlands.Endoscopy.Weighted.Facet
