import Langlands.Endoscopy.Weighted.LeadingChambersPartners
import Langlands.Endoscopy.Weighted.LeadingChambersFaces

/-! # Rational parabolics of the common faces and their descent sections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.ChamberEmbedding

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open Classical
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

variable (M : ChamberEmbedding t S u e)

local notation "ι" => (Function.Embedding.mk M.emb M.emb.injective)
local notation "rG" => (t.rootVectors e R)
local notation "rH" => (u.rootVectors e T)
local notation "bG" => (t.inside e S)
local notation "bH" => (u.inside e (S ∩ T))

variable {N : ℕ}

private theorem exists_at (Y : Inherited t S W v₀ e P) (hN : WaldspurgerGood N (ringChar k))
    (hX : Module.finrank ℤ D.X ≤ N) (ht : t.Invariant e) (hv : t.Position v₀)
    {z : t.flat e ∅} (hz : z ∈ bG)
    (hU : ∀ i, i ∈ U ↔ i ∈ R ∧ e z.val (ratMap D.X (D.datum.root i)) = 0)
    (hq : ∀ i, i ∈ q ↔ i ∈ R ∧ 0 ≤ e z.val (ratMap D.X (D.datum.root i))) :
    Nonempty (Y.Parabolic U q) ∧ t.rootVectors e (q \ U) = posSet rG z := by
  have hc := chartHeightStatement hN hX ht hv Y
  constructor
  · have he : U = faceLevi t e R z := by
      ext i
      rw [hU, faceLevi, Set.mem_ofPred_eq, Transport.inner_rootVector]
    have he' : q = faceRoots t e R R z := by
      ext i
      rw [hq, faceRoots, Set.sdiff_self, Set.empty_union, Set.mem_ofPred_eq,
        Transport.inner_rootVector]
    rw [he, he']
    exact ((Y.top hc).faceRootParabolic z hz).nonempty_parabolic ht
  · rw [t.posSet_rootVectors]
    congr 1
    ext i
    rw [Set.mem_sdiff, hq, hU, Set.mem_ofPred_eq, Transport.inner_rootVector]
    exact ⟨fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 fun he => h.2 ⟨h.1.1, he.symm⟩⟩,
      fun h => ⟨⟨h.1, h.2.le⟩, fun he => h.2.ne' he.2⟩⟩

/-- The ambient absolute root lists give a rational parabolic for every chosen point. -/
theorem ambient_parabolic (Y : Inherited t S W v₀ e P) (hN : WaldspurgerGood N (ringChar k))
    (hX : Module.finrank ℤ D.X ≤ N) (ht : t.Invariant e) (hv : t.Position v₀)
    (Q : Finset (t.flat e ∅)) :
    Nonempty (Y.Parabolic (M.ambientLevi Q) (M.ambientRoots Q)) ∧
    t.rootVectors e (M.ambientRoots Q \ M.ambientLevi Q) = posSet rG (M.point Q) :=
  exists_at Y hN hX ht hv (M.point_mem Q) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- The absolute lists restricted to the centralizer cut out the partner face. -/
theorem centralizer_parabolic (H : Inherited.Centralized o u w₀)
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (hu : u.Invariant e) (hw : u.Position w₀) (Q : Finset (t.flat e ∅)) :
    Nonempty (H.H.Parabolic (M.ambientLevi Q ∩ T) (M.ambientRoots Q ∩ T)) ∧
    u.rootVectors e ((M.ambientRoots Q ∩ T) \ (M.ambientLevi Q ∩ T)) =
      M.partnerRoots (posSet rG (M.point Q)) := by
  obtain ⟨y, hy, he, hem⟩ := M.preimage (M.point_mem Q)
  rw [← hem, M.partnerRoots_posSet]
  apply exists_at H.H hN hX hu hw hy
  · intro i
    simp only [ambientLevi, Set.mem_inter_iff, Set.mem_ofPred_eq, he]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨M.sub h.1, h.2⟩, h.1⟩⟩
  · intro i
    simp only [ambientRoots, Set.mem_inter_iff, Set.mem_ofPred_eq, he]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨M.sub h.1, h.2⟩, h.1⟩⟩

/-- The full face of a rational refinement is the union of the fixed face and the
chosen section in its Levi. This works for every index, including a default point. -/
theorem refined_parabolic (H : Inherited.Centralized o u w₀)
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (hu : u.Invariant e) (hw : u.Position w₀) (Q : Finset (t.flat e ∅))
    (L : Submodule ℝ (t.flat e ∅)) :
    Nonempty (H.H.Parabolic (M.fan.Tl Q L) (M.fan.ql Q L)) ∧
      (u.rootVectors e (M.fan.ql Q L \ M.fan.Tl Q L)).map ι = M.face Q ∪ M.sectionRoots Q L := by
  obtain ⟨⟨K⟩, hk⟩ := M.centralizer_parabolic H hN hX hu hw Q
  have hy : M.sectionPoint Q L ∈ bH := (M.exists_section Q L).choose_spec.1
  have hs : posSet (leviRoots M.image (M.face Q)) (M.emb (M.sectionPoint Q L)) =
      M.sectionRoots Q L := (M.exists_section Q L).choose_spec.2
  refine ⟨(K.faceRootParabolic _ hy).nonempty_parabolic hu, ?_⟩
  have hf : (u.rootVectors e ((M.ambientRoots Q ∩ T) \ (M.ambientLevi Q ∩ T))).map ι =
      M.face Q := by rw [hk, M.image_partnerRoots (M.point_mem Q), face]
  have hl : leviRoots M.image (M.face Q) = (u.rootVectors e (M.ambientLevi Q ∩ T)).map ι := by
    rw [← hf, image, EmbeddedChambers.leviRoots_map,
      (H.H.faceData_chamberEquiv hu K).levi]
  rw [hl, EmbeddedChambers.posSet_map] at hs
  change (u.rootVectors e (faceRoots u e (M.ambientLevi Q ∩ T) (M.ambientRoots Q ∩ T)
    (M.sectionPoint Q L) \ faceLevi u e (M.ambientLevi Q ∩ T) (M.sectionPoint Q L))).map ι = _
  rw [rootVectors_faceRoots_diff, ← hf, ← hs]
  exact @Finset.map_union _ _ (Classical.typeDecidableEq _) _ ι _ _

-- The abstract face equivalence uses classical equality, while the apartment
-- carries the subtype instance. Both compute the same union.
private theorem union_eq {E : Type*} {d d' : DecidableEq E} {A B C : Finset E}
    (h : C = @Union.union _ (@Finset.instUnion E d) A B) :
    C = @Union.union _ (@Finset.instUnion E d') A B := by
  cases Subsingleton.elim d d'
  exact h

/-- The incident chambers for the descent section, with the corresponding embedded heights. -/
theorem exists_refinement (H : Inherited.Centralized o u w₀)
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (hu : u.Invariant e) (hw : u.Position w₀) (Q : Finset (t.flat e ∅))
    (L : Submodule ℝ (t.flat e ∅)) :
    ∃ (J : H.H.Parabolic (M.fan.Tl Q L) (M.fan.ql Q L))
      (X : J.FaceChambers (leviRoots M.image (M.face Q)) M.padded (M.sectionRoots Q L)),
      ∀ (v : rationalPoints H.H.C.G) (c : J.Chambers),
        M.heights H v (M.face Q ∪ (X.chamber c).val.val) =
          X.coord ((H.H.parabolics.chart c.val).height v) := by
  obtain ⟨⟨J⟩, hJ⟩ := M.refined_parabolic H hN hX hu hw Q L
  let X := J.faceChambers H.H.chamberEquiv (H.H.faceData_chamberEquiv hu J)
  obtain ⟨Z, hZ, hc⟩ := X.exists_embedded M.emb
  have hF : M.face Q ∈ faces M.image M.padded :=
    mem_faces_iff.mpr ⟨M.point Q, M.le_padded (M.point_mem Q), rfl⟩
  have hS : M.sectionRoots Q L ⊆ leviRoots M.image (M.face Q) := by
    rw [← (M.exists_section Q L).choose_spec.2]
    exact Finset.filter_subset _ _
  obtain ⟨Z', hZ', hc'⟩ := Z.exists_refined M.fan.hR hF hS (union_eq hJ)
  refine ⟨J, Z', fun v c => Subtype.ext ?_⟩
  have he : (Z.chamber c).val.val = M.face Q ∪ (Z'.chamber c).val.val :=
    union_eq (hc' c).symm
  erw [← he, hc, M.heights_map, hZ', hZ]
  exact congrArg (fun y : bH => M.emb y.val)
    (H.H.chamberHeights_apply H.H.chamberEquiv v c.val)

end Langlands.Endoscopy.Weighted.Facet.ChamberEmbedding
