import Langlands.Endoscopy.Weighted.FacetFaceChambers
import Langlands.Endoscopy.Weighted.FaceHeightDifference
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamiliesFaces
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Reduction of the relative splitting to root, chamber and face data -/

noncomputable section

open scoped RealInnerProductSpace
open Classical

attribute [local instance 2000] Classical.propDecidable

namespace Langlands.GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The common kernel of a subset of the roots is a Levi space of the roots. -/
theorem isLeviSpace_centralSpace {R R' : Finset E} (h : R' ⊆ R) :
    IsLeviSpace R (centralSpace R') := by
  obtain ⟨p, hp, hreg⟩ := exists_isRegular R (centralSpace R')
  refine ⟨p, le_antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · rw [mem_leviSpaceOf_iff]
    intro x hx hxp
    by_contra hne
    refine hreg x hx (fun h0 => hne ?_) hxp
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨y, hy⟩ x]
    change ⟪((restrictedRoot (centralSpace R') x : centralSpace R') : E), y⟫ = 0
    rw [h0, Submodule.coe_zero, inner_zero_left]
  · rw [mem_centralSpace_iff]
    intro α hα
    rw [mem_leviSpaceOf_iff] at hy
    exact hy α (h hα) (mem_centralSpace_iff.mp hp α hα)

/-- A `(G, M)`-orthogonal set of negatives gives an orthogonal set. -/
theorem IsPositiveOrthogonalSet.isOrthogonalHeights {R : Finset E} {a : Submodule ℝ E}
    {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H)) :
    Langlands.Endoscopy.Weighted.IsOrthogonalHeights R a H := by
  intro S hS S' hS' v hv
  obtain ⟨r, -, hr⟩ := hH S hS S' hS' v hv
  refine ⟨-r, ?_⟩
  rw [neg_smul, ← hr]
  simp only [Pi.neg_apply, neg_sub_neg, neg_sub]

/-- The difference of two orthogonal sets is an orthogonal set. -/
theorem isOrthogonalHeights_sub {R : Finset E} {a : Submodule ℝ E} {H K : Finset E → a}
    (hH : Langlands.Endoscopy.Weighted.IsOrthogonalHeights R a H)
    (hK : Langlands.Endoscopy.Weighted.IsOrthogonalHeights R a K) :
    Langlands.Endoscopy.Weighted.IsOrthogonalHeights R a (K - H) := by
  intro S hS S' hS' v hv
  obtain ⟨r, hr⟩ := hH S hS S' hS' v hv
  obtain ⟨s, hs⟩ := hK S hS S' hS' v hv
  refine ⟨s - r, ?_⟩
  rw [sub_smul, ← hr, ← hs]
  simp only [Pi.sub_apply]
  abel

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The Levi roots of a union of faces, computed in two steps. -/
theorem leviRoots_union (R Q Q' : Finset E) :
    leviRoots R (Q ∪ Q') = leviRoots (leviRoots R Q) Q' := by
  ext α
  simp only [leviRoots, Finset.mem_filter, Finset.mem_union, not_or]
  tauto

/-- Every face lies in a chamber. -/
theorem exists_parabolics_superset {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    {Q : Finset E} (hQ : Q ∈ faces R a) : ∃ P ∈ parabolics R a, Q ⊆ P := by
  obtain ⟨p, hp⟩ := exists_isRegular (leviRoots R Q) a
  have hS : posSet (leviRoots R Q) p ∈ parabolics (leviRoots R Q) a :=
    mem_parabolics_iff.mpr ⟨p, hp, rfl⟩
  exact ⟨_, union_mem_parabolics hR hQ hS, Finset.subset_union_left⟩

end Langlands.GMFamily

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Transport

variable (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

omit [FiniteDimensional ℝ V] in
theorem mem_inside {z : t.flat e ∅} : z ∈ t.inside e S ↔ z.val ∈ t.flat e S := Iff.rfl

omit [FiniteDimensional ℝ V] in
theorem inside_anti {A B : Set D.I} (h : A ⊆ B) : t.inside e B ≤ t.inside e A :=
  fun _ hz => t.flat_anti e h hz

/-- A point of the central flat of `S` is orthogonal to the root vectors of `S`. -/
theorem inner_rootVector_eq_zero {i : D.I} (hi : i ∈ S) {z : t.flat e ∅}
    (hz : z ∈ t.inside e S) : ⟪t.rootVector e i, z⟫ = 0 := by
  rw [t.inner_rootVector]
  exact hz.1 _ ⟨i, hi, rfl⟩

theorem rootVectors_mono {A B : Set D.I} (h : A ⊆ B) : t.rootVectors e A ⊆ t.rootVectors e B := by
  intro z hz
  obtain ⟨hz0, i, hi, rfl⟩ := (t.mem_rootVectors e).mp hz
  exact (t.mem_rootVectors e).mpr ⟨hz0, i, h hi, rfl⟩

theorem rootVectors_union (A B : Set D.I) :
    t.rootVectors e (A ∪ B) = t.rootVectors e A ∪ t.rootVectors e B := by
  ext z
  simp only [Finset.mem_union, t.mem_rootVectors e, Set.mem_union]
  constructor
  · rintro ⟨hz, i, hi | hi, rfl⟩
    · exact Or.inl ⟨hz, i, hi, rfl⟩
    · exact Or.inr ⟨hz, i, hi, rfl⟩
  · rintro (⟨hz, i, hi, rfl⟩ | ⟨hz, i, hi, rfl⟩)
    · exact ⟨hz, i, Or.inl hi, rfl⟩
    · exact ⟨hz, i, Or.inr hi, rfl⟩

/-- Selecting roots by a condition on their vectors. -/
theorem rootVectors_sep (A : Set D.I) (p : t.flat e ∅ → Prop) :
    t.rootVectors e {i | i ∈ A ∧ p (t.rootVector e i)} = (t.rootVectors e A).filter p := by
  ext z
  simp only [Finset.mem_filter, t.mem_rootVectors e, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, i, ⟨hi, hpi⟩, rfl⟩
    exact ⟨⟨hz, i, hi, rfl⟩, hpi⟩
  · rintro ⟨⟨hz, i, hi, rfl⟩, hpi⟩
    exact ⟨hz, i, ⟨hi, hpi⟩, rfl⟩

/-- The central flat of `S` is a Levi space of the root vectors of any `T ⊇ S`. -/
theorem isLeviSpace_inside (h : S ⊆ T) :
    IsLeviSpace (t.rootVectors e T) (t.inside e S) := by
  rw [← t.centralSpace_rootVectors e S]
  exact isLeviSpace_centralSpace (t.rootVectors_mono e h)

/-- The relative space of `S` in `T`, inside the fixed apartment. -/
def relativeIso (S T : Set D.I) :
    ↥(t.inside e S ⊓ (t.inside e T)ᗮ) ≃ₗᵢ[ℝ] t.relative e S T where
  toFun z := ⟨z.val.val, z.property.1, fun y hy => by
    have := z.property.2 ⟨y, t.flat_anti e (Set.empty_subset T) hy⟩ hy
    exact this⟩
  invFun z := ⟨⟨z.val, t.flat_anti e (Set.empty_subset S) z.property.1⟩, z.property.1,
    fun y hy => z.property.2 y.val hy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

end Transport

/-- The Levi roots of the face of a point `h` inside the Levi roots `T`. -/
def faceLevi (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D) (T : Set D.I)
    (h : t.flat e ∅) : Set D.I :=
  {i | i ∈ T ∧ ⟪t.rootVector e i, h⟫ = 0}

/-- The roots of the parabolic of the face of a point `h` inside the parabolic roots `q`
with Levi roots `T`: the roots of `q` outside `T` and the roots of `T` that are
nonnegative at `h`. -/
def faceRoots (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D) (T q : Set D.I)
    (h : t.flat e ∅) : Set D.I :=
  (q \ T) ∪ {i | i ∈ T ∧ 0 ≤ ⟪t.rootVector e i, h⟫}

variable (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

theorem faceRoots_diff_faceLevi (h : t.flat e ∅) :
    faceRoots t e T q h \ faceLevi t e T h =
      (q \ T) ∪ {i | i ∈ T ∧ 0 < ⟪t.rootVector e i, h⟫} := by
  ext i
  simp only [faceRoots, faceLevi, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, not_and]
  constructor
  · rintro ⟨hq | ⟨hi, h0⟩, hn⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hi, lt_of_le_of_ne h0 (Ne.symm (hn hi))⟩
  · rintro (⟨hq, hT⟩ | ⟨hi, h0⟩)
    · exact ⟨Or.inl ⟨hq, hT⟩, fun hi => absurd hi hT⟩
    · exact ⟨Or.inr ⟨hi, h0.le⟩, fun _ => h0.ne'⟩

/-- The face of the parabolic of a point: the root vectors of `q` outside `T` together with
the root vectors of `T` positive at `h`. -/
theorem rootVectors_faceRoots_diff (h : t.flat e ∅) :
    t.rootVectors e (faceRoots t e T q h \ faceLevi t e T h) =
      t.rootVectors e (q \ T) ∪ posSet (t.rootVectors e T) h := by
  rw [faceRoots_diff_faceLevi, t.rootVectors_union,
    t.rootVectors_sep e T (fun z => 0 < ⟪z, h⟫)]
  rfl

/-- The inner face of a point `h` of the central flat of `S` at which some root vector of `T`
is positive. -/
def InnerFace.ofPoint (hST : S ⊆ T) (hTq : T ⊆ q) (h : t.flat e ∅) (hh : h ∈ t.inside e S)
    (hne : posSet (t.rootVectors e T) h ≠ ∅) : InnerFace S T q where
  levi := faceLevi t e T h
  roots := faceRoots t e T q h
  contains i hi := ⟨hST hi, t.inner_rootVector_eq_zero e hi hh⟩
  proper := by
    refine ssubset_of_subset_not_superset (fun i hi => hi.1) (fun hsub => hne ?_)
    ext z
    simp only [mem_posSet, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hz
    obtain ⟨-, i, hi, rfl⟩ := (t.mem_rootVectors e).mp hz
    exact ((hsub hi).2).le
  sub := by
    rintro i (⟨hq, -⟩ | ⟨hi, -⟩)
    · exact hq
    · exact hTq hi

theorem InnerFace.positive_ofPoint (hST : S ⊆ T) (hTq : T ⊆ q) (h : t.flat e ∅)
    (hh : h ∈ t.inside e S) (hne : posSet (t.rootVectors e T) h ≠ ∅) :
    (InnerFace.ofPoint t e hST hTq h hh hne).positive t e = posSet (t.rootVectors e T) h := by
  have hset : (T ∩ faceRoots t e T q h) \ faceLevi t e T h =
      {i | i ∈ T ∧ 0 < ⟪t.rootVector e i, h⟫} := by
    ext i
    simp only [faceRoots, faceLevi, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
      Set.mem_ofPred_eq, not_and]
    constructor
    · rintro ⟨⟨hi, ⟨-, hn⟩ | ⟨-, h0⟩⟩, hz⟩
      · exact absurd hi hn
      · exact ⟨hi, lt_of_le_of_ne h0 (Ne.symm (hz hi))⟩
    · rintro ⟨hi, h0⟩
      exact ⟨⟨hi, Or.inr ⟨hi, h0.le⟩⟩, fun _ => h0.ne'⟩
  unfold InnerFace.positive
  change t.rootVectors e ((T ∩ faceRoots t e T q h) \ faceLevi t e T h) = _
  rw [hset, t.rootVectors_sep e T (fun z => 0 < ⟪z, h⟫)]
  rfl

/-- The faces of the root vectors of `T` on the central flat of `S` other than `∅`. -/
def faceIndex (S T : Set D.I) : Finset (Finset (t.flat e ∅)) :=
  (faces (t.rootVectors e T) (t.inside e S)).erase ∅

/-- A point of the central flat of `S` defining the `j`-th nonempty face. -/
def facePoint (S T : Set D.I) (j : Fin (faceIndex t e S T).card) : t.flat e ∅ :=
  (mem_faces_iff.mp (Finset.mem_of_mem_erase ((faceIndex t e S T).equivFin.symm j).property)).choose

theorem facePoint_spec (S T : Set D.I) (j : Fin (faceIndex t e S T).card) :
    facePoint t e S T j ∈ t.inside e S ∧
      ((faceIndex t e S T).equivFin.symm j).val = posSet (t.rootVectors e T) (facePoint t e S T j) :=
  (mem_faces_iff.mp (Finset.mem_of_mem_erase ((faceIndex t e S T).equivFin.symm j).property)).choose_spec

theorem posSet_facePoint_ne (S T : Set D.I) (j : Fin (faceIndex t e S T).card) :
    posSet (t.rootVectors e T) (facePoint t e S T j) ≠ ∅ := by
  rw [← (facePoint_spec t e S T j).2]
  exact Finset.ne_of_mem_erase ((faceIndex t e S T).equivFin.symm j).property

/-- The inner faces of the points `facePoint`, one for each nonempty face. -/
def innerFaces (hST : S ⊆ T) (hTq : T ⊆ q) : Fin (faceIndex t e S T).card → InnerFace S T q :=
  fun j => InnerFace.ofPoint t e hST hTq (facePoint t e S T j) (facePoint_spec t e S T j).1
    (posSet_facePoint_ne t e S T j)

theorem positive_innerFaces (hST : S ⊆ T) (hTq : T ⊆ q) (j : Fin (faceIndex t e S T).card) :
    (innerFaces t e hST hTq j).positive t e = ((faceIndex t e S T).equivFin.symm j).val := by
  rw [innerFaces, InnerFace.positive_ofPoint, (facePoint_spec t e S T j).2]

/-- The inner faces `innerFaces` enumerate the nonempty faces once each. -/
theorem enumerates_innerFaces (hST : S ⊆ T) (hTq : T ⊆ q) (hT : IsRootSet (t.rootVectors e T)) :
    Enumerates t e (innerFaces t e hST hTq) := by
  refine ⟨hT, t.isLeviSpace_inside e hST, fun j j' hjj => ?_, fun r => ⟨?_, ?_⟩⟩
  · have h' : ((faceIndex t e S T).equivFin.symm j).val =
        ((faceIndex t e S T).equivFin.symm j').val := by
      rw [← positive_innerFaces t e hST hTq, ← positive_innerFaces t e hST hTq]
      exact hjj
    exact (faceIndex t e S T).equivFin.symm.injective (Subtype.ext h')
  · rintro ⟨j, rfl⟩
    rw [positive_innerFaces]
    have h' := ((faceIndex t e S T).equivFin.symm j).property
    exact ⟨Finset.mem_of_mem_erase h', Finset.ne_of_mem_erase h'⟩
  · rintro ⟨hr, hne⟩
    refine ⟨(faceIndex t e S T).equivFin ⟨r, Finset.mem_erase.mpr ⟨hne, hr⟩⟩, ?_⟩
    rw [positive_innerFaces, Equiv.symm_apply_apply]

/-- The face space of a face with Levi root vectors those of `T` is the central flat of `T`. -/
theorem faceSpace_eq_inside (hST : S ⊆ T) {F₀ : Finset (t.flat e ∅)}
    (hlevi : leviRoots (t.rootVectors e R) F₀ = t.rootVectors e T) :
    faceSpace (t.rootVectors e R) (t.inside e S) F₀ = t.inside e T := by
  unfold faceSpace
  rw [hlevi]
  change t.inside e S ⊓ centralSpace (t.rootVectors e T) = _
  rw [t.centralSpace_rootVectors e T]
  exact inf_eq_right.mpr (t.inside_anti e hST)

/-- The face space of the face of a point `h` lies in the central flat of the Levi roots of
the face. -/
theorem faceSpace_posSet_le (h : t.flat e ∅) :
    faceSpace (t.rootVectors e T) (t.inside e S) (posSet (t.rootVectors e T) h) ≤
      t.inside e (faceLevi t e T h) := by
  intro v hv
  rw [← t.centralSpace_rootVectors e, mem_centralSpace_iff]
  intro α hα
  obtain ⟨hα0, i, ⟨hi, hih⟩, rfl⟩ := (t.mem_rootVectors e).mp hα
  have hmem : t.rootVector e i ∈ leviRoots (t.rootVectors e T) (posSet (t.rootVectors e T) h) := by
    simp only [leviRoots, Finset.mem_filter, mem_posSet, inner_neg_left, hih, lt_irrefl,
      and_false, not_false_eq_true, neg_zero, and_self, and_true]
    exact (t.mem_rootVectors e).mpr ⟨hα0, i, hi, rfl⟩
  have hv' := (Submodule.mem_inf.mp hv).2
  simp only [Submodule.mem_iInf] at hv'
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hv' _ hmem)

namespace Inherited

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t e} {v₀ : ToralPoint D ℚ} {W : Words I}

omit [FiniteDimensional ℝ V] in
/-- The Levi roots of a rational parabolic are among its roots: the Lie algebra of the Levi
lies in the Lie algebra of the parabolic. -/
theorem Parabolic.levi_subset_roots {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q) :
    T ⊆ q := by
  intro i hi
  by_contra hq
  have := J.affineQ
  let z : T → SeparableClosure F := Pi.single ⟨i, hi⟩ 1
  have hl : Lie.targetMapLinear J.l (SeparableClosure F) =
      (Lie.targetMapLinear J.Q.p (SeparableClosure F)).comp
        (Lie.targetMapLinear J.Q.l (SeparableClosure F)) := by
    rw [← Lie.targetMapLinear_comp, J.Q.inclusion]
  have hmem : Y.C.expand (0, insertRoots J.sub z) ∈
      LinearMap.range (Lie.targetMapLinear J.Q.p (SeparableClosure F)) := by
    rw [← J.restricts.expand 0 z, hl]
    exact ⟨_, rfl⟩
  have h0 := (J.lie 0 (insertRoots J.sub z)).mp hmem ⟨i, J.sub hi⟩ hq
  simp [insertRoots, z, hi] at h0

variable (Y : Inherited t S W v₀ e P)

/-- The coordinates in the central flat of `S`, inside the fixed apartment, of the heights
of `M`. -/
def coord : (rationalCharacters Y.M.G →+ ℝ) →ₗ[ℝ] t.inside e S where
  toFun H := t.intoInside e (le_refl S) ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm H)
  map_add' H H' := by
    apply Subtype.ext
    apply Subtype.ext
    simp [Transport.intoInside]
  map_smul' c H := by
    apply Subtype.ext
    apply Subtype.ext
    simp [Transport.intoInside]

omit [FiniteDimensional ℝ V] in
theorem coord_val (H : rationalCharacters Y.M.G →+ ℝ) :
    ((Y.coord H : t.flat e ∅) : V) =
      ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm H : V) := rfl

/-- The coordinates of the heights `H_P(g)` of the chambers of `M`, indexed by the chambers of
the root vectors through a dictionary `c` (`0` away from the chambers). -/
def chamberHeights (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (g : rationalPoints Y.C.G) : Finset (t.flat e ∅) → t.inside e S := fun Q =>
  if hQ : Q ∈ GMFamily.parabolics (t.rootVectors e R) (t.inside e S) then
    Y.coord ((Y.parabolics.chart (c.symm ⟨Q, hQ⟩)).height g) else 0

theorem chamberHeights_apply
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (g : rationalPoints Y.C.G) (b : Fin (Y.parabolics.n + 1)) :
    Y.chamberHeights c g (c b).val = Y.coord ((Y.parabolics.chart b).height g) := by
  simp [chamberHeights]

variable {Y}

/-- **Euclidean data of a rational parabolic** for a chamber dictionary `c`: the root vectors
of `q` outside `T` form a face of the root vectors of `G` on the central flat of `S`, with Levi
root vectors those of `T`; the chambers of `M` lying in `J.Q` are those whose chamber contains
the face; and the height of `J.Q` is the orthogonal projection to the flat of `T` of the
height of any such chamber. -/
structure Parabolic.FaceData
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (J : Y.Parabolic T q) : Prop where
  face : t.rootVectors e (q \ T) ∈ GMFamily.faces (t.rootVectors e R) (t.inside e S)
  levi : leviRoots (t.rootVectors e R) (t.rootVectors e (q \ T)) = t.rootVectors e T
  chamber (b : Fin (Y.parabolics.n + 1)) :
    SubgroupFunctor.range (Y.parabolics.chart b).p ≤ SubgroupFunctor.range J.Q.p ↔
      t.rootVectors e (q \ T) ⊆ (c b).val
  height (b : J.Chambers) (g : rationalPoints Y.C.G) :
    ((J.heightVector g : V) - ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm
      ((Y.parabolics.chart b.val).height g) : V)) ∈ (t.flat e T)ᗮ

/-- The Euclidean chambers of the face of `J` given by its face data. -/
def Parabolic.faceChambers
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (J : Y.Parabolic T q) (hJ : J.FaceData c) :
    J.FaceChambers (t.rootVectors e R) (t.inside e S) (t.rootVectors e (q \ T)) where
  chamber := c.subtypeEquiv fun b => hJ.chamber b
  coord := Y.coord
  isometry := (LinearIsometryEquiv.ofEq _ _
    (by rw [faceSpace_eq_inside t e J.contains hJ.levi])).trans (t.relativeIso e S T)
  project H := by
    apply Subtype.ext
    set U := t.inside e S ⊓
      (faceSpace (t.rootVectors e R) (t.inside e S) (t.rootVectors e (q \ T)))ᗮ with hU_def
    have hU : U = t.inside e S ⊓ (t.inside e T)ᗮ := by
      rw [hU_def, faceSpace_eq_inside t e J.contains hJ.levi]
    change ((U.orthogonalProjectionOnto (Y.coord H : t.flat e ∅) : t.flat e ∅) : V) =
      (t.relative e S T).starProjection
        (((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm H : t.flat e S) : V)
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · have hm := (le_of_eq hU) (U.orthogonalProjectionOnto (Y.coord H : t.flat e ∅)).property
      exact ((t.relativeIso e S T) ⟨_, hm⟩).property
    · intro w hw
      have hw' : (⟨w, t.flat_anti e (Set.empty_subset S) hw.1⟩ : t.flat e ∅) ∈ U := by
        rw [hU]
        exact ((t.relativeIso e S T).symm ⟨w, hw⟩).property
      exact Submodule.sub_starProjection_mem_orthogonal (K := U) (Y.coord H : t.flat e ∅) _ hw'

/-- The face weight of `J` as the twisted weight of the Levi roots of its face, at the
chamber heights. -/
theorem Parabolic.faceWeight_eq_twistedWeight_of_faceData
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (J : Y.Parabolic T q) (hJ : J.FaceData c) (hR : IsRootSet (t.rootVectors e R))
    (g : rationalPoints Y.C.G)
    (hpos : IsPositiveOrthogonalSet (t.rootVectors e R) (t.inside e S) (-Y.chamberHeights c g)) :
    (J.faceWeight g : ℂ) = twistedWeight (leviRoots (t.rootVectors e R) (t.rootVectors e (q \ T)))
      (t.inside e S) (fun Q => Y.chamberHeights c g (t.rootVectors e (q \ T) ∪ Q)) := by
  refine (J.faceChambers c hJ).faceWeight_eq_twistedWeight weightHull hR
    (t.isLeviSpace_inside e Y.sub) hJ.face g (Y.chamberHeights c g) (fun b => ?_) hpos
  exact Y.chamberHeights_apply c g b.val

end Inherited

/-! ### The three intermediate statements -/

/-- **The root vectors of `G` form a root set** (Borel–Tits): for inherited data `Y`, the
nonzero restrictions to the fixed apartment `t.flat e ∅` of the absolute roots `R` are a root
set for the invariant inner product. -/
def RootSetStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → Inherited t S W v₀ e P →
    IsRootSet (t.rootVectors e R)

/-- **Chamber dictionary, positivity and face data** (Arthur 1981, §§1–2): there is a
bijection `c` between the rational parabolics of `Y` with Levi `M` and the chambers of the root
vectors of `G` on the central flat of `S`, sending a parabolic to its positive roots, such that
the negatives of the coordinates of the heights `H_P(g)` form a positive orthogonal set, and
every rational parabolic `J` of `Y` has the face data `J.FaceData c`. -/
def FaceChamberStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → ∀ Y : Inherited t S W v₀ e P,
    ∃ c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S),
      (∀ g, IsPositiveOrthogonalSet (t.rootVectors e R) (t.inside e S) (-Y.chamberHeights c g)) ∧
      ∀ {T q : Set D.I} (J : Y.Parabolic T q), J.FaceData c

/-- **Rational parabolics of the faces**: for a rational parabolic of `Y` with Levi roots `T`
and roots `q`, and a point `h` of the central flat of `S` at which some root vector of `T` is
positive, there is a rational parabolic of `Y` whose Levi roots are the roots of `T` vanishing
at `h` and whose roots are those of `q` outside `T` and those of `T` nonnegative at `h`. -/
def FaceParabolicStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → ∀ (Y : Inherited t S W v₀ e P) {T q : Set D.I}
    (_ : Y.Parabolic T q) (h : t.flat e ∅), h ∈ t.inside e S →
    posSet (t.rootVectors e T) h ≠ ∅ →
    Nonempty (Y.Parabolic (faceLevi t e T h) (faceRoots t e T q h))

namespace Inherited

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t e} {v₀ : ToralPoint D ℚ} {W : Words I} {Y : Inherited t S W v₀ e P}

/-- One term of the splitting: the term of the Euclidean splitting formula at the face of a
point `h` is the face weight of a parabolic `L` of the face times the relative function `u` at
the difference of the heights of `L`. -/
theorem Parabolic.face_term
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (hR : IsRootSet (t.rootVectors e R))
    (hpos : ∀ g, IsPositiveOrthogonalSet (t.rootVectors e R) (t.inside e S)
      (-Y.chamberHeights c g))
    (J : Y.Parabolic T q) (hJ : J.FaceData c) {h : t.flat e ∅} (hh : h ∈ t.inside e S)
    (L : Y.Parabolic (faceLevi t e T h) (faceRoots t e T q h)) (hL : L.FaceData c)
    (g x : rationalPoints Y.C.G) :
    twistedWeight (leviRoots (t.rootVectors e T) (posSet (t.rootVectors e T) h)) (t.inside e S)
        (fun Q => Y.chamberHeights c g
          (t.rootVectors e (q \ T) ∪ (posSet (t.rootVectors e T) h ∪ Q))) *
      splittingFunction (t.rootVectors e T) (t.inside e S) (posSet (t.rootVectors e T) h)
        (faceHeight (t.rootVectors e T) (t.inside e S)
          ((fun Q => Y.chamberHeights c (g * x) (t.rootVectors e (q \ T) ∪ Q)) -
            fun Q => Y.chamberHeights c g (t.rootVectors e (q \ T) ∪ Q))
          (posSet (t.rootVectors e T) h)) =
    (L.faceWeight g : ℂ) *
      splittingFunction (t.rootVectors e T) (t.inside e S) (posSet (t.rootVectors e T) h)
        (t.intoInside e L.contains (L.heightVector (g * x) - L.heightVector g)) := by
  have hRT : IsRootSet (t.rootVectors e T) := by
    rw [← hJ.levi]; exact isRootSet_leviRoots hR hJ.face
  have hFj : t.rootVectors e (faceRoots t e T q h \ faceLevi t e T h) =
      t.rootVectors e (q \ T) ∪ posSet (t.rootVectors e T) h :=
    rootVectors_faceRoots_diff t e h
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [L.faceWeight_eq_twistedWeight_of_faceData c hL hR g (hpos g), hFj, leviRoots_union,
      hJ.levi]
    simp only [Finset.union_assoc]
  · apply splittingFunction_eq_of_sub_mem_orthogonal
    have hQmem : posSet (t.rootVectors e T) h ∈
        GMFamily.faces (t.rootVectors e T) (t.inside e S) :=
      mem_faces_iff.mpr ⟨h, hh, rfl⟩
    have hex := exists_parabolics_superset hRT hQmem
    unfold faceHeight
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hP, hQP⟩ := hex.choose_spec
    have hP₀ : t.rootVectors e (q \ T) ∪ hex.choose ∈
        GMFamily.parabolics (t.rootVectors e R) (t.inside e S) :=
      union_mem_parabolics hR hJ.face (by rw [hJ.levi]; exact hP)
    have hcb : (c (c.symm ⟨_, hP₀⟩)).val = t.rootVectors e (q \ T) ∪ hex.choose := by
      rw [Equiv.apply_symm_apply]
    have hb : SubgroupFunctor.range (Y.parabolics.chart (c.symm ⟨_, hP₀⟩)).p ≤
        SubgroupFunctor.range L.Q.p := by
      rw [hL.chamber, hcb, hFj]
      exact Finset.union_subset_union (subset_refl _) hQP
    have hH : ∀ g', Y.chamberHeights c g' (t.rootVectors e (q \ T) ∪ hex.choose) =
        Y.coord ((Y.parabolics.chart (c.symm ⟨_, hP₀⟩)).height g') := by
      intro g'
      have := Y.chamberHeights_apply c g' (c.symm ⟨_, hP₀⟩)
      rwa [hcb] at this
    have h₁ := hL.height ⟨_, hb⟩ g
    have h₂ := hL.height ⟨_, hb⟩ (g * x)
    intro v hv
    have hv' : (v : V) ∈ t.flat e (faceLevi t e T h) := faceSpace_posSet_le t e h hv
    rw [Submodule.coe_inner]
    refine Submodule.inner_right_of_mem_orthogonal hv' ?_
    convert Submodule.neg_mem _ (Submodule.sub_mem _ h₂ h₁) using 1
    simp only [Pi.sub_apply, hH, Submodule.coe_sub, coord_val, Transport.intoInside]
    abel

/-- **The splitting in one field, from the pieces.** -/
theorem Parabolic.splits_of_pieces (h0 : SplittingAtZeroStatement.{w})
    (hR : IsRootSet (t.rootVectors e R))
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (hpos : ∀ g, IsPositiveOrthogonalSet (t.rootVectors e R) (t.inside e S)
      (-Y.chamberHeights c g))
    (hdata : ∀ {T q : Set D.I} (J : Y.Parabolic T q), J.FaceData c)
    (hface : ∀ {T q : Set D.I} (_ : Y.Parabolic T q) (h : t.flat e ∅), h ∈ t.inside e S →
      posSet (t.rootVectors e T) h ≠ ∅ →
      Nonempty (Y.Parabolic (faceLevi t e T h) (faceRoots t e T q h)))
    (J : Y.Parabolic T q) :
    ∃ L : ∀ j, Y.Parabolic (innerFaces t e J.contains J.levi_subset_roots j).levi
        (innerFaces t e J.contains J.levi_subset_roots j).roots,
      J.Splits (a := innerFaces t e J.contains J.levi_subset_roots) L := by
  have hJ := hdata J
  have hRT : IsRootSet (t.rootVectors e T) := by
    rw [← hJ.levi]; exact isRootSet_leviRoots hR hJ.face
  have haT : IsLeviSpace (t.rootVectors e T) (t.inside e S) := t.isLeviSpace_inside e J.contains
  have hpos' : ∀ g', IsPositiveOrthogonalSet (t.rootVectors e T) (t.inside e S)
      (fun Q => (-Y.chamberHeights c g') (t.rootVectors e (q \ T) ∪ Q)) := fun g' => by
    rw [← hJ.levi]
    exact isPositiveOrthogonalSet_face hR hJ.face (hpos g')
  have hO : ∀ g', IsOrthogonalHeights (t.rootVectors e T) (t.inside e S)
      (fun Q => Y.chamberHeights c g' (t.rootVectors e (q \ T) ∪ Q)) := fun g' =>
    IsPositiveOrthogonalSet.isOrthogonalHeights (hpos' g')
  refine ⟨fun j => (hface J (facePoint t e S T j) (facePoint_spec t e S T j).1
    (posSet_facePoint_ne t e S T j)).some, fun g x => ?_⟩
  have hsum := twistedWeight_add_of_splitting h0 hRT haT (hO g)
    (isOrthogonalHeights_sub (hO g) (hO (g * x)))
  rw [add_sub_cancel] at hsum
  rw [J.faceWeight_eq_twistedWeight_of_faceData c hJ hR (g * x) (hpos (g * x)),
    J.faceWeight_eq_twistedWeight_of_faceData c hJ hR g (hpos g), hJ.levi, hsum,
    ← Finset.add_sum_erase _ _ (empty_mem_faces _ _), leviRoots_empty, splittingFunction_empty,
    mul_one]
  congr 1
  · simp only [Finset.empty_union]
  change ∑ Q ∈ faceIndex t e S T, _ = _
  rw [← Finset.sum_coe_sort (faceIndex t e S T),
    ← (faceIndex t e S T).equivFin.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [InnerFace.kernel, positive_innerFaces, (facePoint_spec t e S T j).2]
  exact Parabolic.face_term c hR hpos J hJ (facePoint_spec t e S T j).1 _ (hdata _) g x

end Inherited

/-- **Reduction of the relative splitting** (Waldspurger 2009, §4.7, formula (5), for the
actual heights): the splitting at zero, the root set of the root vectors, the chamber
dictionary with its face data and the rational parabolics of the faces imply
`FaceSplittingStatement`. -/
theorem faceSplitting_of_pieces (h0 : SplittingAtZeroStatement.{w})
    (h1 : RootSetStatement.{i,x,y,r,u,w})
    (h2 : FaceChamberStatement.{i,x,y,r,u,w}) (h2' : FaceChamberStatement.{i,x,y,r,u',w})
    (h3 : FaceParabolicStatement.{i,x,y,r,u,w}) (h3' : FaceParabolicStatement.{i,x,y,r,u',w}) :
    FaceSplittingStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ N hN hX he hv
    Y Y' J J'
  have hR := h1 hN hX he hv Y
  obtain ⟨c, hpos, hdata⟩ := h2 hN hX he hv Y
  obtain ⟨c', hpos', hdata'⟩ := h2' hN hX he hv Y'
  have hJ := hdata J
  have hRT : IsRootSet (t.rootVectors e T) := by
    rw [← hJ.levi]; exact isRootSet_leviRoots hR hJ.face
  exact ⟨_, innerFaces t e J.contains J.levi_subset_roots,
    enumerates_innerFaces t e _ _ hRT,
    J.splits_of_pieces h0 hR c hpos hdata (h3 hN hX he hv Y),
    J'.splits_of_pieces h0 hR c' hpos' hdata' (h3' hN hX he hv Y')⟩


end Langlands.Endoscopy.Weighted.Facet
