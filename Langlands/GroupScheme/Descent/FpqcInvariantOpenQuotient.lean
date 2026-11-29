import Langlands.GroupScheme.Descent.InvariantQuasiAffineOpen
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Quotients of invariant opens and their transition maps -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.Descent

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S}

namespace Datum

/-- Restriction of the target projection to the same source open as the
restricted source projection. -/
theorem targetRestrictPullback (D : Datum p G) {W : G.X.left.Opens}
    (hW : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W) :
    IsPullback ((D.relationScheme.isoOfEq hW).hom ≫ (D.target ∣_ W))
      (D.source ⁻¹ᵁ W).ι W.ι D.target :=
  (isPullback_morphismRestrict D.target W).of_iso' (D.relationScheme.isoOfEq hW)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

end Datum

/-- A cartesian quotient of an invariant open for the relation of a Čech datum. -/
structure InvariantOpenQuotient (D : Datum p G) (W : G.X.left.Opens) where
  invariant : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W
  obj : Over B
  proj : W.toScheme ⟶ obj.left
  square : IsPullback (W.ι ≫ G.X.hom) proj p obj.hom
  relation {T : Scheme.{u}} (a b : T ⟶ W.toScheme) (r : T ⟶ D.relationScheme) :
    r ≫ D.source = a ≫ W.ι → r ≫ D.target = b ≫ W.ι → a ≫ proj = b ≫ proj

namespace InvariantOpenQuotient

variable {D : Datum p G} {U V W : G.X.left.Opens}

/-- The quotient obtained by quasi-affine descent on an invariant open. -/
def ofIsQuasiAffine [IsAffine B] [IsAffine S] [Flat p] [Surjective p]
    [W.toScheme.IsQuasiAffine] (hW : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W) :
    InvariantOpenQuotient D W :=
  let h := D.exists_quotient_of_invariant_isQuasiAffine W hW
  ⟨hW, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2⟩

instance (Q : InvariantOpenQuotient D W) [Flat p] : Flat Q.proj :=
  MorphismProperty.of_isPullback (P := @Flat) Q.square inferInstance

instance (Q : InvariantOpenQuotient D W) [Surjective p] : Surjective Q.proj :=
  MorphismProperty.of_isPullback (P := @Surjective) Q.square inferInstance

instance (Q : InvariantOpenQuotient D W) [QuasiCompact p] : QuasiCompact Q.proj :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) Q.square inferInstance

private theorem restrictOpen_invariant (Q : InvariantOpenQuotient D W) (E : Q.obj.left.Opens) :
    D.source ⁻¹ᵁ (W.ι ''ᵁ Q.proj ⁻¹ᵁ E) = D.target ⁻¹ᵁ (W.ι ''ᵁ Q.proj ⁻¹ᵁ E) := by
  let src := D.source ∣_ W
  let tgt := (D.relationScheme.isoOfEq Q.invariant).hom ≫ (D.target ∣_ W)
  have hs : src ≫ W.ι = (D.source ⁻¹ᵁ W).ι ≫ D.source := morphismRestrict_ι _ _
  have ht : tgt ≫ W.ι = (D.source ⁻¹ᵁ W).ι ≫ D.target := (D.targetRestrictPullback Q.invariant).w
  have hrel := Q.relation src tgt (D.source ⁻¹ᵁ W).ι hs.symm ht.symm
  rw [← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
        (isPullback_morphismRestrict D.source W),
    ← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
        (D.targetRestrictPullback Q.invariant)]
  change (D.source ⁻¹ᵁ W).ι ''ᵁ (src ⁻¹ᵁ Q.proj ⁻¹ᵁ E) =
    (D.source ⁻¹ᵁ W).ι ''ᵁ (tgt ⁻¹ᵁ Q.proj ⁻¹ᵁ E)
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hrel]

/-- Restrict a cartesian quotient to the inverse image of an open of the quotient. -/
def restrictOpen (Q : InvariantOpenQuotient D W) (E : Q.obj.left.Opens) :
    InvariantOpenQuotient D (W.ι ''ᵁ Q.proj ⁻¹ᵁ E) :=
  let V := Q.proj ⁻¹ᵁ E
  let e := W.ι.isoImage V
  { invariant := Q.restrictOpen_invariant E
    obj := Over.mk (E.ι ≫ Q.obj.hom)
    proj := e.inv ≫ (Q.proj ∣_ E)
    square := ((isPullback_morphismRestrict Q.proj E).paste_vert Q.square.flip).flip.of_iso'
      e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
        exact (reassoc_of% (W.ι.isoImage_inv_ι V)) G.X.hom)
      (by simp) (by simp) (by simp)
    relation := by
      intro T a b r ha hb
      apply (cancel_mono E.ι).mp
      have hf : e.inv ≫ V.ι ≫ W.ι = (W.ι ''ᵁ V).ι := W.ι.isoImage_inv_ι V
      have h := Q.relation (a ≫ e.inv ≫ V.ι) (b ≫ e.inv ≫ V.ι) r
        (by simpa only [Category.assoc, hf] using ha)
        (by simpa only [Category.assoc, hf] using hb)
      simpa only [Category.assoc, morphismRestrict_ι] using h }

/-- Equal images in the quotient give the endpoints of a relation arrow. -/
theorem exists_relation_of_proj_eq (Q : InvariantOpenQuotient D W)
    {T : Scheme.{u}} (a b : T ⟶ W.toScheme) (hab : a ≫ Q.proj = b ≫ Q.proj) :
    ∃ r : T ⟶ D.relationScheme, r ≫ D.source = a ≫ W.ι ∧ r ≫ D.target = b ≫ W.ι := by
  have hbase : (a ≫ W.ι) ≫ G.X.hom ≫ p = (b ≫ W.ι ≫ G.X.hom) ≫ p := by
    have h : W.ι ≫ G.X.hom ≫ p = Q.proj ≫ Q.obj.hom :=
      (Category.assoc _ _ _).symm.trans Q.square.w
    simpa only [Category.assoc, ← h] using congrArg (· ≫ Q.obj.hom) hab
  let r := D.arrow (a ≫ W.ι) (b ≫ W.ι ≫ G.X.hom) hbase
  have hs : r ≫ D.source = a ≫ W.ι := D.arrow_source _ _ _
  let c := IsOpenImmersion.lift W.ι (r ≫ D.target) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : r x ∈ D.source ⁻¹ᵁ W := by
      change D.source (r x) ∈ W
      rw [← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply]
      exact (a x).property
    rw [Q.invariant] at hx
    exact hx)
  have hc : c ≫ W.ι = r ≫ D.target := IsOpenImmersion.lift_fac _ _ _
  have hcb : c = b := Q.square.hom_ext
    (by
      rw [← Category.assoc, hc, Category.assoc]
      dsimp only [r]
      rw [D.arrow_target_assoc, D.move_base])
    ((Q.relation a c r hs hc.symm).symm.trans hab)
  exact ⟨r, hs, hc.symm.trans (congrArg (· ≫ W.ι) hcb)⟩

variable (P : InvariantOpenQuotient D U) (Q : InvariantOpenQuotient D V)

private theorem inclusion_invariant (h : U ≤ V) {T : Scheme.{u}} (a b : T ⟶ U.toScheme)
    (hab : a ≫ P.proj = b ≫ P.proj) :
    a ≫ G.X.left.homOfLE h ≫ Q.proj = b ≫ G.X.left.homOfLE h ≫ Q.proj := by
  obtain ⟨r, hs, ht⟩ := P.exists_relation_of_proj_eq a b hab
  simpa only [Category.assoc] using Q.relation (a ≫ G.X.left.homOfLE h)
    (b ≫ G.X.left.homOfLE h) r (by simp only [Category.assoc, Scheme.homOfLE_ι, hs])
    (by simp only [Category.assoc, Scheme.homOfLE_ι, ht])

variable [Flat p] [Surjective p] [QuasiCompact p]

/-- The transition between two quotient charts obtained from an inclusion of invariant opens. -/
def map (h : U ≤ V) : P.obj.left ⟶ Q.obj.left :=
  EffectiveEpi.desc P.proj (G.X.left.homOfLE h ≫ Q.proj) (P.inclusion_invariant Q h)

@[reassoc (attr := simp)] theorem proj_map (h : U ≤ V) :
    P.proj ≫ P.map Q h = G.X.left.homOfLE h ≫ Q.proj :=
  EffectiveEpi.fac P.proj _ (P.inclusion_invariant Q h)

@[reassoc (attr := simp)] theorem map_base (h : U ≤ V) : P.map Q h ≫ Q.obj.hom = P.obj.hom := by
  apply (cancel_epi P.proj).mp
  rw [P.proj_map_assoc, ← Q.square.w, ← P.square.w]
  simp only [Category.assoc, Scheme.homOfLE_ι_assoc]

/-- The quotient transition pulls back to the inclusion of the original opens. -/
theorem map_square (h : U ≤ V) :
    IsPullback (G.X.left.homOfLE h) P.proj Q.proj (P.map Q h) := by
  refine IsPullback.of_right ?_ (P.proj_map Q h).symm Q.square
  simpa only [Category.assoc, Scheme.homOfLE_ι_assoc, map_base] using P.square

instance map_isOpenImmersion (h : U ≤ V) : IsOpenImmersion (P.map Q h) :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (P.map_square Q h)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

@[simp] theorem map_id : P.map P le_rfl = 𝟙 _ := by
  apply (cancel_epi P.proj).mp
  rw [proj_map, Scheme.homOfLE_rfl, Category.id_comp, Category.comp_id]

@[reassoc] theorem map_comp (H : InvariantOpenQuotient D W) (h : U ≤ V) (k : V ≤ W) :
    P.map Q h ≫ Q.map H k = P.map H (h.trans k) := by
  have hc : G.X.left.homOfLE h ≫ G.X.left.homOfLE k = G.X.left.homOfLE (h.trans k) := by
    apply (cancel_mono W.ι).mp
    simp only [Category.assoc, Scheme.homOfLE_ι]
  apply (cancel_epi P.proj).mp
  simp only [proj_map, proj_map_assoc, reassoc_of% hc]

/-- A point of a chart whose quotient image lies in a smaller chart lies in the smaller open. -/
theorem mem_of_proj_eq (h : U ≤ V) (x : V.toScheme) (y : P.obj.left)
    (hxy : Q.proj x = P.map Q h y) : V.ι x ∈ U := by
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (P.map_square Q h) x y hxy
  rw [← hz, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  exact z.property

end InvariantOpenQuotient
end Langlands.GroupScheme.Descent
