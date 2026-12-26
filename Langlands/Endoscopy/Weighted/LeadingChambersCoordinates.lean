import Langlands.Endoscopy.Weighted.LeadingChambers
import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction
import Langlands.Endoscopy.Weighted.NestedParabolicProof
import Langlands.Endoscopy.Weighted.FacetNestedChart

/-! # Characters and height coordinates at a leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie RealInnerProductSpace

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T U q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
  {Y : Inherited t S W v₀ e P} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G} {l : T ⊆ R}

namespace Inherited

/-- Evaluate an arbitrary real cocharacter on rational characters of the Levi by first
projecting it onto the fixed central flat. -/
def evalVector (Y : Inherited t S W v₀ e P) : V →ₗ[ℝ] (rationalCharacters Y.M.G →+ ℝ) :=
  (Y.M.eval t e).comp (t.flat e S).orthogonalProjectionOnto.toLinearMap

theorem evalVector_apply (ht : t.Invariant e) (v : V) (χ : rationalCharacters Y.M.G) :
    Y.evalVector v χ = e v (ratMap D.X (LeviHeight.restrict Y.M.p Y.M.L χ)) :=
  Transport.eval_orthogonalProjection ht Y.sub _ (fun a => Y.M.reflection_character a χ)
    (Y.levi.weight_restrict Y.realizes χ) v

omit [FiniteDimensional ℝ V] in
theorem coord_eval_val (Y : Inherited t S W v₀ e P) (v : t.flat e S) :
    ((Y.coord (Y.M.eval t e v) : t.flat e ∅) : V) = v.val :=
  congrArg Subtype.val ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm_apply_apply v)

theorem coord_evalVector_val (Y : Inherited t S W v₀ e P) (v : V) :
    ((Y.coord (Y.evalVector v) : t.flat e ∅) : V) = (t.flat e S).starProjection v :=
  Y.coord_eval_val _

omit [FiniteDimensional ℝ V] in
/-- Restriction of the aligned torus marking to the two original Levi subgroups. -/
theorem Centralized.Aligned.levi_restricts (h : H.Aligned l s g) :
    (Y.M.rechart g).Restricts H.H.M Set.inter_subset_left H.i :=
  (Y.levi.rechart g).of_comp (h.restricts.trans H.H.levi) Set.inter_subset_left H.square.symm

theorem Centralized.Aligned.eval_comp (h : H.Aligned l s g) (ht : t.Invariant e)
    (v : u.flat e (S ∩ T)) :
    (H.H.M.eval u e v).comp (characterRestrict H.i) = Y.evalVector v.val := by
  apply AddMonoidHom.ext
  intro χ
  rw [evalVector_apply ht]
  exact congrArg (fun x => e v.val (ratMap D.X x)) (h.levi_restricts.character χ)

namespace Parabolic

variable (J : Y.Parabolic U q)

/-- The image on the larger Levi only depends on the projection to its fixed central flat. -/
theorem evalVector_comp (ht : t.Invariant e) (v : V) :
    (Y.evalVector v).comp (characterRestrict J.j) =
      J.L.eval t e ((t.flat e U).orthogonalProjectionOnto v) := by
  apply AddMonoidHom.ext
  intro χ
  rw [AddMonoidHom.comp_apply, evalVector_apply ht, J.retains.character]
  exact (Transport.eval_orthogonalProjection ht J.sub _ (fun a => J.L.reflection_character a χ)
    (J.restricts.weight_restrict Y.realizes χ) v).symm

/-- The kernel of restriction to a face Levi is perpendicular to its central flat. -/
theorem coord_mem_orthogonal (ht : t.Invariant e) (φ : rationalCharacters Y.M.G →+ ℝ)
    (hφ : φ.comp (characterRestrict J.j) = 0) :
    (Y.coord φ : t.flat e ∅) ∈ (t.inside e U)ᗮ := by
  obtain ⟨v, rfl⟩ := Y.height.surjective φ
  have he : Y.evalVector v.val = Y.M.eval t e v := by
    change Y.M.eval t e ((t.flat e S).orthogonalProjectionOnto v.val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [← he, J.evalVector_comp ht] at hφ
  have hz : (t.flat e U).orthogonalProjectionOnto v.val = 0 :=
    J.height.injective (hφ.trans (map_zero _).symm)
  intro x hx
  change ⟪x.val, ((Y.coord (Y.M.eval t e v) : t.flat e ∅) : V)⟫ = 0
  rw [coord_eval_val]
  exact (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz) x.val hx

/-- A parabolic height is the restriction of each of its chamber heights. -/
theorem height_eq_chamber_comp (ht : t.Invariant e)
    {c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S)}
    (hd : J.FaceData c) (b : J.Chambers) (x : rationalPoints Y.C.G) :
    J.Q.height x = ((Y.parabolics.chart b.val).height x).comp (characterRestrict J.j) := by
  let v := (LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm
    ((Y.parabolics.chart b.val).height x)
  have he : Y.evalVector v.val = (Y.parabolics.chart b.val).height x := by
    change Y.M.eval t e ((t.flat e S).orthogonalProjectionOnto v.val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact (LinearEquiv.ofBijective (Y.M.eval t e) Y.height).apply_symm_apply _
  have hp : (t.flat e U).orthogonalProjectionOnto v.val = J.heightVector x := by
    apply Subtype.ext
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact (J.heightVector x).property
    · simpa only [neg_sub] using (t.flat e U)ᗮ.neg_mem (hd.height b x)
  rw [← he, J.evalVector_comp ht, hp, J.eval_heightVector]

end Parabolic

namespace Centralized.Aligned

variable (h : H.Aligned l s g) (J : Y.Parabolic U q) (K : H.H.Parabolic (U ∩ T) (q ∩ T))
  {m : K.L.G ⟶ J.L.G}

include h

omit [FiniteDimensional ℝ V] in
/-- The comparison of torus markings for a pair of face Levis. -/
theorem face_restricts (hm : m ≫ J.l = K.l ≫ H.j) :
    (J.L.rechart (g ≫ J.j.hom.hom)).Restricts K.L Set.inter_subset_left m := by
  have hr := J.restricts.rechart (g ≫ J.j.hom.hom)
  rw [Category.assoc, ← Grp.comp_hom_hom, J.inclusion] at hr
  exact hr.of_comp (h.restricts.trans K.restricts) Set.inter_subset_left hm

/-- A lift of the difference of the two evaluations to a height on the original Levi. -/
theorem evalVector_sub_comp (ht : t.Invariant e) (hm : m ≫ J.l = K.l ≫ H.j)
    (v' : u.flat e (U ∩ T)) (v : t.flat e U) :
    (Y.evalVector (v.val - v'.val)).comp (characterRestrict J.j) =
      J.L.eval t e v - (K.L.eval u e v').comp (characterRestrict m) := by
  apply AddMonoidHom.ext
  intro χ
  rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    evalVector_apply ht, J.retains.character, map_sub, LinearMap.sub_apply]
  have hc : LeviHeight.restrict K.L.p K.L.L (characterRestrict m χ) =
      LeviHeight.restrict J.L.p J.L.L χ := (h.face_restricts J K hm).character χ
  exact congrArg (fun x => J.L.eval t e v χ - e v'.val (ratMap D.X x)) hc.symm

end Centralized.Aligned

/-- Coordinates of an evaluated vector can be computed in the fixed apartment using any
vector with the same scalar products against the fixed central flat. -/
theorem coord_evalVector_eq (Y : Inherited t S W v₀ e P) (v : V) (x : t.flat e ∅)
    (hx : ∀ y ∈ t.inside e S, ⟪y, x⟫ = ⟪y.val, v⟫) :
    Y.coord (Y.evalVector v) = (t.inside e S).orthogonalProjectionOnto x := by
  apply Subtype.ext
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact (Y.coord (Y.evalVector v)).property
  intro y hy
  rw [inner_sub_right, hx y hy]
  change _ - ⟪y.val, ((Y.coord (Y.evalVector v) : t.flat e ∅) : V)⟫ = 0
  rw [coord_evalVector_val, ← inner_sub_right]
  exact Submodule.sub_starProjection_mem_orthogonal (K := t.flat e S) v _ hy

end Inherited

namespace LeadingFan

variable (f : LeadingFan t S u e)

omit [Finite k] in
theorem inner_embedding_of_mem (x : t.flat e ∅) (hx : x ∈ t.inside e S) (y : u.flat e ∅) :
    ⟪x, f.embedding y⟫ = ⟪x.val, y.val⟫ := by
  obtain ⟨z, hzx, hz⟩ := f.fixes ⟨x.val, hx⟩
  have hz' : f.embedding ⟨z.val, u.flat_anti e (Set.empty_subset _) z.property⟩ = x := hz
  calc
    _ = ⟪f.embedding ⟨z.val, u.flat_anti e (Set.empty_subset _) z.property⟩, f.embedding y⟫ :=
      by rw [hz']
    _ = ⟪z.val, y.val⟫ := f.embedding.inner_map_map _ _
    _ = _ := by rw [hzx]

/-- Orthogonal projection of the centralizer height gives restriction of characters. -/
theorem coord_restrict (h : H.Aligned l s g) (ht : t.Invariant e)
    (φ : rationalCharacters H.H.M.G →+ ℝ) :
    (Y.coord (φ.comp (characterRestrict H.i)) : t.flat e ∅) =
      (t.inside e S).starProjection (f.embedding (H.H.coord φ : u.flat e ∅)) := by
  obtain ⟨v, rfl⟩ := H.H.height.surjective φ
  rw [h.eval_comp ht]
  apply congrArg Subtype.val (Y.coord_evalVector_eq _ _ ?_)
  intro y hy
  rw [f.inner_embedding_of_mem y hy, H.H.coord_eval_val]

/-- The projected difference in the common apartment represents a lift of the difference
of the two face heights. -/
theorem exists_lift (h : H.Aligned l s g) (ht : t.Invariant e) (Q : Finset (t.flat e ∅))
    (J : Y.Parabolic (f.Tg Q) (f.pg Q)) (K : H.H.Parabolic (f.Tg Q ∩ T) (f.pg Q ∩ T))
    {m : K.L.G ⟶ J.L.G} (hm : m ≫ J.l = K.l ≫ H.j)
    (v' : u.flat e (f.Tg Q ∩ T)) (v : t.flat e (f.Tg Q)) :
    ∃ φ : rationalCharacters Y.M.G →+ ℝ,
      φ.comp (characterRestrict J.j) = J.L.eval t e v - (K.L.eval u e v').comp (characterRestrict m) ∧
      (Y.coord φ : t.flat e ∅) = (f.κ Q v' v : t.flat e ∅) := by
  refine ⟨_, h.evalVector_sub_comp J K ht hm v' v, ?_⟩
  change _ = f.b.starProjection
    (⟨v.val, t.flat_anti e (Set.empty_subset _) v.property⟩ -
      f.embedding ⟨v'.val, u.flat_anti e (Set.empty_subset _) v'.property⟩)
  rw [f.flat]
  apply congrArg Subtype.val (Y.coord_evalVector_eq _ _ ?_)
  intro y hy
  rw [inner_sub_right, inner_sub_right, f.inner_embedding_of_mem y hy]
  rfl

end LeadingFan

end Langlands.Endoscopy.Weighted.Facet
