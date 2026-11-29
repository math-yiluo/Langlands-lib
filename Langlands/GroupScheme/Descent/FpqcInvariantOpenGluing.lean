import Langlands.GroupScheme.Descent.FpqcInvariantOpenQuotient
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Gluing the quotients of invariant quasi-affine opens -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.Descent.Datum

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)

/-- The preorder of invariant quasi-affine open subschemes. -/
abbrev InvariantQuasiAffineOpens :=
  { W : G.X.left.Opens // W.toScheme.IsQuasiAffine ∧ D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W }

namespace InvariantQuasiAffineOpens

variable (W : G.X.left.Opens)

private abbrev Charts :=
  { U : G.X.left.Opens //
    U.toScheme.IsQuasiAffine ∧ D.source ⁻¹ᵁ U = D.target ⁻¹ᵁ U ∧ U ≤ W }

local notation "J" => Charts D W

private abbrev incl (i : J) : i.1.toScheme ⟶ W.toScheme :=
  G.X.left.homOfLE i.2.2.2

@[reassoc (attr := simp)]
private theorem incl_ι (i : J) : incl D W i ≫ W.ι = i.1.ι :=
  G.X.left.homOfLE_ι i.2.2.2

private theorem incl_apply (i : J) (x : i.1.toScheme) :
    W.ι (incl D W i x) = i.1.ι x := by
  rw [← Scheme.Hom.comp_apply, incl_ι]

private theorem incl_apply_mk (i : J) (x : W.toScheme) (hx : W.ι x ∈ i.1) :
    incl D W i ⟨W.ι x, hx⟩ = x := by
  apply W.ι.isOpenEmbedding.injective
  rw [incl_apply]
  rfl

private theorem mem_opensRange_incl (i : J) (x : W.toScheme) :
    x ∈ (incl D W i).opensRange ↔ W.ι x ∈ i.1 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [incl_apply]
    exact y.2
  · intro hx
    exact ⟨⟨W.ι x, hx⟩, incl_apply_mk D W i x hx⟩

private def inter [QuasiSeparatedSpace G.X.left] (i j : J) : J := by
  let U := i.1 ⊓ j.1
  have hi : i.1.toScheme.IsQuasiAffine := i.2.1
  have hj : j.1.toScheme.IsQuasiAffine := j.2.1
  have hU : IsCompact (U : Set G.X.left) :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace i.1.toScheme)).inter_of_isOpen
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace j.1.toScheme))
      i.1.isOpen j.1.isOpen
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  refine ⟨U, Scheme.IsQuasiAffine.of_isImmersion (G.X.left.homOfLE inf_le_left), ?_,
    inf_le_left.trans i.2.2.2⟩
  simp only [U, Scheme.Hom.preimage_inf, i.2.2.1, j.2.2.1]

private theorem hom_le {i j : J} (f : i ⟶ j) : i.1 ≤ j.1 := leOfHom f

variable [IsAffine B] [IsAffine S] [Flat p] [Surjective p] [QuasiCompact p]

private def quotient (i : J) : InvariantOpenQuotient D i.1 :=
  let _ : i.1.toScheme.IsQuasiAffine := i.2.1
  InvariantOpenQuotient.ofIsQuasiAffine i.2.2.1

local notation "Q" => quotient D W

private def diagram : J ⥤ Scheme.{u} where
  obj i := (Q i).obj.left
  map f := (Q _).map (Q _) (hom_le D W f)
  map_id i := (Q i).map_id
  map_comp f g := ((Q _).map_comp (Q _) (Q _) (hom_le D W f) (hom_le D W g)).symm

local notation "F" => diagram D W

private instance {i j : J} (f : i ⟶ j) : IsOpenImmersion ((diagram D W).map f) :=
  (Q i).map_isOpenImmersion (Q j) (hom_le D W f)

variable [QuasiSeparatedSpace G.X.left]

private instance : (F ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k fi fj xi xj h
    change ((diagram D W).map fi) xi = ((diagram D W).map fj) xj at h
    obtain ⟨x, hx⟩ := (Q k).proj.surjective (((diagram D W).map fi) xi)
    have hxi := (Q i).mem_of_proj_eq (Q k) (hom_le D W fi) x xi hx
    have hxj := (Q j).mem_of_proj_eq (Q k) (hom_le D W fj) x xj (hx.trans h)
    let l := inter D W i j
    let li : l ⟶ i := CategoryTheory.homOfLE (show l.1 ≤ i.1 from inf_le_left)
    let lj : l ⟶ j := CategoryTheory.homOfLE (show l.1 ≤ j.1 from inf_le_right)
    let z : l.1.toScheme := ⟨k.1.ι x, ⟨hxi, hxj⟩⟩
    have hz_on_k (hle : l.1 ≤ k.1) : G.X.left.homOfLE hle z = x := by
      apply k.1.ι.isOpenEmbedding.injective
      exact congrArg (fun f : l.1.toScheme ⟶ G.X.left ↦ f z) (G.X.left.homOfLE_ι hle)
    refine ⟨l, li, lj, (Q l).proj z, ?_, ?_⟩
    · change ((diagram D W).map li) ((Q l).proj z) = xi
      apply ((diagram D W).map fi).isOpenEmbedding.injective
      have heq : (Q l).proj ≫ (diagram D W).map (li ≫ fi) =
          G.X.left.homOfLE (hom_le D W (li ≫ fi)) ≫ (Q k).proj :=
        (Q l).proj_map (Q k) _
      have hz := congrArg (fun f : l.1.toScheme ⟶ (diagram D W).obj k ↦ f z) heq
      simp only [Functor.map_comp, Scheme.Hom.comp_apply] at hz
      rw [hz_on_k] at hz
      exact hz.trans hx
    · change ((diagram D W).map lj) ((Q l).proj z) = xj
      apply ((diagram D W).map fj).isOpenEmbedding.injective
      have heq : (Q l).proj ≫ (diagram D W).map (lj ≫ fj) =
          G.X.left.homOfLE (hom_le D W (lj ≫ fj)) ≫ (Q k).proj :=
        (Q l).proj_map (Q k) _
      have hz := congrArg (fun f : l.1.toScheme ⟶ (diagram D W).obj k ↦ f z) heq
      simp only [Functor.map_comp, Scheme.Hom.comp_apply] at hz
      rw [hz_on_k] at hz
      exact hz.trans (hx.trans h)

private def toBase : colimit F ⟶ B :=
  colimit.desc F
    { pt := B
      ι :=
        { app i := (Q i).obj.hom
          naturality := by
            intro i j f
            exact ((Q i).map_base (Q j) (hom_le D W f)).trans (Category.comp_id _).symm } }

@[reassoc (attr := simp)]
private theorem ι_toBase (i : J) : colimit.ι F i ≫ toBase D W = (Q i).obj.hom := by
  unfold toBase
  rw [colimit.ι_desc]

private theorem proj_compatible {i j : J} (f : i ⟶ j) :
    G.X.left.homOfLE (hom_le D W f) ≫ (Q j).proj ≫ colimit.ι F j =
      (Q i).proj ≫ colimit.ι F i := by
  rw [← InvariantOpenQuotient.proj_map_assoc]
  exact congrArg ((Q i).proj ≫ ·) (colimit.w F f)

private abbrev Covers := ∀ x : W.toScheme, ∃ i : J, W.ι x ∈ i.1

private def cover (covers : Covers D W) : W.toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers _ (fun i : J ↦ i.1.toScheme) (incl D W) (by
    intro x
    obtain ⟨i, hi⟩ := covers x
    exact ⟨i, ⟨W.ι x, hi⟩, incl_apply_mk D W i x hi⟩)

private theorem proj_overlap (i j : J) :
    pullback.fst (incl D W i) (incl D W j) ≫ (Q i).proj ≫ colimit.ι F i =
      pullback.snd (incl D W i) (incl D W j) ≫ (Q j).proj ≫ colimit.ι F j := by
  let h := isPullback_opens_inf_le i.2.2.2 j.2.2.2
  apply (cancel_epi h.isoPullback.hom).mp
  simp only [← Category.assoc, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  let l := inter D W i j
  let li : l ⟶ i := CategoryTheory.homOfLE (show l.1 ≤ i.1 from inf_le_left)
  let lj : l ⟶ j := CategoryTheory.homOfLE (show l.1 ≤ j.1 from inf_le_right)
  exact (proj_compatible D W li).trans (proj_compatible D W lj).symm

private def proj (covers : Covers D W) : W.toScheme ⟶ colimit F :=
  (cover D W covers).glueMorphisms (fun i ↦ (Q i).proj ≫ colimit.ι F i) (proj_overlap D W)

@[reassoc (attr := simp)]
private theorem ι_proj (covers : Covers D W) (i : J) :
    incl D W i ≫ proj D W covers = (Q i).proj ≫ colimit.ι F i := by
  change (cover D W covers).f i ≫
      (cover D W covers).glueMorphisms (fun j ↦ (Q j).proj ≫ colimit.ι F j) (proj_overlap D W) =
    (Q i).proj ≫ colimit.ι F i
  exact (cover D W covers).ι_glueMorphisms _ (proj_overlap D W) i

private theorem chart_apply (covers : Covers D W) (i : J) (z : i.1.toScheme) :
    proj D W covers (incl D W i z) = colimit.ι F i ((Q i).proj z) :=
  congrArg (fun f : i.1.toScheme ⟶ colimit F ↦ f z) (ι_proj D W covers i)

private theorem chart_preimage (covers : Covers D W) (i : J) :
    proj D W covers ⁻¹ᵁ (colimit.ι F i).opensRange = (incl D W i).opensRange := by
  ext x
  change (proj D W covers x ∈ (colimit.ι F i).opensRange) ↔
    x ∈ (incl D W i).opensRange
  rw [mem_opensRange_incl]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨j, hj⟩ := covers x
    let z : j.1.toScheme := ⟨W.ι x, hj⟩
    have hz : colimit.ι F j ((Q j).proj z) = proj D W covers x := by
      exact (chart_apply D W covers j z).symm.trans
        (congrArg (fun w : W.toScheme ↦ proj D W covers w) (incl_apply_mk D W j x hj))
    obtain ⟨k, ki, kj, w, _, hw⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp (hy.trans hz.symm)
    exact (hom_le D W ki) ((Q k).mem_of_proj_eq (Q j) (hom_le D W kj) z w hw.symm)
  · intro hx
    let z : i.1.toScheme := ⟨W.ι x, hx⟩
    exact ⟨(Q i).proj z, (chart_apply D W covers i z).symm.trans
      (congrArg (fun w : W.toScheme ↦ proj D W covers w) (incl_apply_mk D W i x hx))⟩

private theorem chart_square (covers : Covers D W) (i : J) :
    IsPullback (Q i).proj (incl D W i) (colimit.ι F i) (proj D W covers) :=
  IsOpenImmersion.isPullback _ _ _ _ (ι_proj D W covers i) (chart_preimage D W covers i)

private theorem square (covers : Covers D W) :
    IsPullback (W.ι ≫ G.X.hom) (proj D W covers) p (toBase D W) := by
  refine IsPullback.flip (Scheme.isPullback_of_openCover _ _ _ _
    (Scheme.IsLocallyDirected.openCover F) ?_)
  intro i
  change J at i
  change IsPullback (pullback.snd (proj D W covers) (colimit.ι F i))
    (pullback.fst (proj D W covers) (colimit.ι F i) ≫ W.ι ≫ G.X.hom)
    (colimit.ι F i ≫ toBase D W) p
  rw [ι_toBase]
  let h := (chart_square D W covers i).flip
  exact (Q i).square.flip.of_iso' h.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by
      rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← incl_ι_assoc D W i, ← Category.assoc,
        h.isoPullback_inv_fst]) (by simp) (by simp)

private theorem relation (covers : Covers D W) {T : Scheme.{u}}
    (a b : T ⟶ W.toScheme) (r : T ⟶ D.relationScheme)
    (ha : r ≫ D.source = a ≫ W.ι) (hb : r ≫ D.target = b ≫ W.ι) :
    a ≫ proj D W covers = b ≫ proj D W covers := by
  let U (i : J) : T.Opens := (a ≫ W.ι) ⁻¹ᵁ i.1
  let 𝒰 : T.OpenCover :=
    Scheme.Cover.mkOfCovers _ (fun i : J ↦ (U i).toScheme)
      (fun i ↦ (U i).ι) (by
        intro x
        obtain ⟨i, hi⟩ := covers (a x)
        have hx : x ∈ U i := by
          change (a ≫ W.ι) x ∈ i.1
          rwa [Scheme.Hom.comp_apply]
        exact ⟨i, ⟨x, hx⟩, rfl⟩)
  apply 𝒰.hom_ext
  intro i
  change (U i).ι ≫ (a ≫ proj D W covers) = (U i).ι ≫ (b ≫ proj D W covers)
  have hEq : U i = (b ≫ W.ι) ⁻¹ᵁ i.1 := by
    unfold U
    rw [← ha, ← hb, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, i.2.2.1]
  let ai := (a ≫ W.ι) ∣_ i.1
  let bi := (T.isoOfEq hEq).hom ≫ ((b ≫ W.ι) ∣_ i.1)
  have hai : ai ≫ i.1.ι = (U i).ι ≫ a ≫ W.ι := morphismRestrict_ι _ _
  have hbi : bi ≫ i.1.ι = (U i).ι ≫ b ≫ W.ι := by
    simp only [bi, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hai' : ai ≫ incl D W i = (U i).ι ≫ a := by
    apply (cancel_mono W.ι).mp
    simpa only [Category.assoc, incl_ι] using hai
  have hbi' : bi ≫ incl D W i = (U i).ι ≫ b := by
    apply (cancel_mono W.ι).mp
    simpa only [Category.assoc, incl_ι] using hbi
  have hq := (Q i).relation ai bi ((U i).ι ≫ r)
    (by rw [Category.assoc, ha, hai]) (by rw [Category.assoc, hb, hbi])
  simp only [← reassoc_of% hai', ← reassoc_of% hbi', ι_proj D W covers i]
  exact (reassoc_of% hq) (colimit.ι F i)

/-- Invariant quasi-affine charts give a cartesian quotient of the open they cover. -/
def invariantOpenQuotient (hW : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W)
    (hcover : ∀ x ∈ W, ∃ i : D.InvariantQuasiAffineOpens, i.1 ≤ W ∧ x ∈ i.1) :
    InvariantOpenQuotient D W :=
  let covers : Covers D W := by
    intro x
    obtain ⟨i, hle, hx⟩ := hcover (W.ι x) x.2
    exact ⟨⟨i.1, i.2.1, i.2.2, hle⟩, hx⟩
  { invariant := hW
    obj := Over.mk (toBase D W)
    proj := proj D W covers
    square := square D W covers
    relation := relation D W covers }

/-- A cover by invariant quasi-affine opens makes the underlying descent datum effective. -/
def schemeSolution (covers : ∀ x : G.X.left, ∃ i : D.InvariantQuasiAffineOpens, x ∈ i.1) :
    SchemeSolution D :=
  let quotientTop := invariantOpenQuotient D ⊤ (by simp) (fun x _ ↦ by
    obtain ⟨i, hx⟩ := covers x
    exact ⟨i, le_top, hx⟩)
  let e := G.X.left.topIso
  { obj := quotientTop.obj
    proj := e.inv ≫ quotientTop.proj
    square := quotientTop.square.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [e, ← Scheme.topIso_hom]) (by simp) (by simp) (by simp)
    relation := by
      simpa only [Category.assoc] using quotientTop.relation
        (D.source ≫ e.inv) (D.target ≫ e.inv) (𝟙 _)
        (by simp [e, ← Scheme.topIso_hom]) (by simp [e, ← Scheme.topIso_hom]) }

end InvariantQuasiAffineOpens
end Langlands.GroupScheme.Descent.Datum
