import Langlands.Endoscopy.Weighted.LeadingChambersModel
import Langlands.Endoscopy.Weighted.LeadingChambersPairs
import Langlands.Endoscopy.Weighted.LeadingChambersCoordinates
import Langlands.Endoscopy.Weighted.FacetWeightSplitProof

/-! # Chamber partners and height inequalities for an embedded centralizer -/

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

include Y in
/-- A regular point of the ambient Levi flat gives a regular point of the centralizer Levi
flat, since the vanishing absolute roots in the smaller root list belong to `S ∩ T`. -/
theorem partner_mem {Q : Finset (t.flat e ∅)} (hQ : Q ∈ parabolics rG bG) :
    M.partnerRoots Q ∈ parabolics rH bH := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hQ
  obtain ⟨y, hy, he, hem⟩ := M.preimage hx.1
  rw [← hem, partnerRoots_posSet]
  apply u.posSet_mem_parabolics e hy
  intro a ha hz
  refine ⟨(Y.inner_eq_zero_iff_of_isRegular hx (M.sub ha)).mp ?_, ha⟩
  rw [Transport.inner_rootVector, he]
  rwa [Transport.inner_rootVector] at hz

variable (H)

/-- The index of the rational parabolic with the partner roots. -/
def partner (b : Fin (Y.parabolics.n + 1)) : Fin (H.H.parabolics.n + 1) :=
  H.H.chamberEquiv.symm ⟨_, M.partner_mem (Y := Y) (Y.chamberEquiv b).property⟩

theorem partner_eq (b : Fin (Y.parabolics.n + 1)) :
    (H.H.chamberEquiv (M.partner H b)).val = M.partnerRoots (Y.chamberEquiv b).val := by
  rw [partner, Equiv.apply_symm_apply]

variable {H}

/-- Each partner maps into the original parabolic, with the fixed map of Levi subgroups. -/
theorem exists_map (h : H.Aligned l s g) (b : Fin (Y.parabolics.n + 1)) :
    ∃ p : (H.H.parabolics.chart (M.partner H b)).P ⟶ (Y.parabolics.chart b).P,
      (H.H.parabolics.chart (M.partner H b)).l ≫ p = H.i ≫ (Y.parabolics.chart b).l ∧
        p ≫ (Y.parabolics.chart b).p = (H.H.parabolics.chart (M.partner H b)).p ≫ H.j := by
  obtain ⟨x, hx, he⟩ := mem_parabolics_iff.mp (Y.chamberEquiv b).property
  obtain ⟨y, -, hxy, hem⟩ := M.preimage hx.1
  refine h.exists_chamber_map _ _ hxy he ?_
  change (H.H.chamberEquiv (M.partner H b)).val = _
  rw [partner_eq, he, ← hem, partnerRoots_posSet]

omit [Finite k] in
/-- Labels identify the centralizer chamber with the intersection of the ambient chamber
and the available labels. -/
theorem labels_eq {Q : Finset (t.flat e ∅)} (hQ : Q ∈ parabolics rG bG) :
    rootLabels M.emb rG (M.partnerRoots Q) = centralizerFace (rootLabels M.emb rG rH) Q := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hQ
  obtain ⟨y, -, -, rfl⟩ := M.preimage hx.1
  rw [M.partnerRoots_posSet, LabelsChambers.posSet, centralizerFace_posSet (rootLabels_subset _ _ _)]

/-- The two chamber dictionaries, using labels on the centralizer side. -/
def chambers (h : H.Aligned l s g) (ht : t.Invariant e) :
    CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i
      rG (rootLabels M.emb rG rH) bG ((bH).map M.emb.toLinearMap) where
  ambient := Y.parabolics
  centralizer := H.H.parabolics
  levi := H.i
  coord := Y.coord
  coord' := (M.emb.toLinearMap.comp ((bH).subtype.comp H.H.coord)).codRestrict _
    (fun φ => ⟨_, (H.H.coord φ).property, rfl⟩)
  restrict := M.fan.coord_restrict h ht
  chamber := Y.chamberEquiv
  chamber' := H.H.chamberEquiv.trans (LabelsChambers.of_map M.emb bH M.cover).equiv
  partner := M.partner H
  parabolic b := (M.exists_map h b).choose
  map_levi b := (M.exists_map h b).choose_spec.1
  map_parabolic b := (M.exists_map h b).choose_spec.2
  face b := by
    change rootLabels M.emb rG (H.H.chamberEquiv (M.partner H b)).val = _
    rw [M.partner_eq]
    exact M.labels_eq (Y.chamberEquiv b).property

variable (H)

/-- Heights indexed by the actual embedded roots. Away from chambers only their values on
the preimages of the finite sets of labels are used. -/
def heights (v : rationalPoints H.H.C.G) (P : Finset (t.flat e ∅)) : M.padded :=
  let y := H.H.chamberHeights H.H.chamberEquiv v (P.preimage ι (ι).injective.injOn)
  ⟨M.emb y.val, (le_sup_left : (bH).map M.emb.toLinearMap ≤ M.padded) ⟨_, y.property, rfl⟩⟩

theorem heights_map (v : rationalPoints H.H.C.G) (P : Finset (u.flat e ∅)) :
    (M.heights H v (P.map ι)).val = M.emb (H.H.chamberHeights H.H.chamberEquiv v P).val := by
  simp only [heights, Finset.preimage_map]

theorem positive_heights {N : ℕ} (hN : WaldspurgerGood N (ringChar k))
    (hX : Module.finrank ℤ D.X ≤ N) (hu : u.Invariant e) (hw : u.Position w₀)
    (v : rationalPoints H.H.C.G) : IsPositiveOrthogonalSet M.image M.padded (-M.heights H v) := by
  have hy := H.H.isPositiveOrthogonalSet_of_form_lt faceParabolicStatement hN hX hu hw
    H.H.formLtAcrossWalls v
  refine EmbeddedChambers.positive M.emb rH bH M.rootsH (u.isLeviSpace_inside e H.H.sub) hy ?_
  intro P _
  rw [Pi.neg_apply, Pi.neg_apply, Submodule.coe_neg, Submodule.coe_neg, heights_map, map_neg]

variable {H} (h : H.Aligned l s g) (ht : t.Invariant e)

/-- Restriction of the partner height is projection to the original Levi flat. -/
theorem restricted {P : Finset (t.flat e ∅)} (hp : P ∈ parabolics rG bG)
    (v : rationalPoints H.H.C.G) :
    ((M.chambers h ht).restrictedHeight v P).val =
      (bG).starProjection (M.heights H v ((M.partnerRoots P).map ι)).val := by
  rw [CentralizerChambers.restrictedHeight, dite_eq_left hp, M.heights_map]
  change (Y.coord (((H.H.parabolics.chart (M.partner H (Y.chamberEquiv.symm ⟨P, hp⟩))).height v).comp
    (characterRestrict H.i))).val = _
  have he := M.partner_eq H (Y.chamberEquiv.symm ⟨P, hp⟩)
  rw [Equiv.apply_symm_apply] at he
  rw [← he, Inherited.chamberHeights_apply]
  exact M.fan.coord_restrict h ht _

/-- A regular ambient point has a unique chamber above it in the embedded arrangement. -/
theorem under (v : rationalPoints H.H.C.G) :
    HeightsUnder rG M.image bG M.padded ((M.chambers h ht).restrictedHeight v) (M.heights H v) := by
  intro x hx P hp hsub
  have hQ : posSet rG x ∈ parabolics rG bG := mem_parabolics_iff.mpr ⟨x, hx, rfl⟩
  have hmem := (EmbeddedChambers.mem_iff M.emb rH bH).mpr (M.partner_mem (Y := Y) hQ)
  rw [M.image_partnerRoots hx.1] at hmem
  have he := eq_of_subset_of_mem_parabolics M.fan.hR hp hmem hsub
  rw [M.restricted h ht hQ, M.image_partnerRoots hx.1, he]

/-- A partner of a chamber containing a direction in its closure still contains that
direction in its closure. Projection therefore preserves the supporting inequalities. -/
theorem positive_restricted (v : rationalPoints H.H.C.G)
    (hy : IsPositiveOrthogonalSet M.image M.padded (-M.heights H v)) :
    IsPositiveOrthogonalSet rG bG (-(M.chambers h ht).restrictedHeight v) := by
  apply SupportsChambers.positive
  intro x P hp hs Q hq
  have hP := (EmbeddedChambers.mem_iff M.emb rH bH).mpr (M.partner_mem (Y := Y) hp)
  have hQ := (EmbeddedChambers.mem_iff M.emb rH bH).mpr (M.partner_mem (Y := Y) hq)
  have hsub : posSet M.image x.val ⊆ (M.partnerRoots P).map ι := by
    rw [← M.image_partnerRoots x.property, Finset.map_subset_map]
    exact M.partnerRoots_mono hs
  have hk := SupportsChambers.of_positive M.fan.hR M.fan.ha hy
    ⟨x.val, M.le_padded x.property⟩ _ hP hsub _ hQ
  simp only [Pi.neg_apply, inner_neg_right, Submodule.coe_inner] at hk ⊢
  rw [M.restricted h ht hq, M.restricted h ht hp]
  have hpair (y : t.flat e ∅) : ⟪x.val, (bG).starProjection y⟫ = ⟪x.val, y⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x y
  simp only [Submodule.coe_inner] at hpair
  rw [hpair, hpair]
  exact hk

end Langlands.Endoscopy.Weighted.Facet.ChamberEmbedding
