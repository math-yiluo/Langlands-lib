import Langlands.Ngo.Hitchin.NormOverlap
import Langlands.GroupScheme.LocalGroupIso

/-! # Descent of the cameral norm to the regular open -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u v w d e f

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace RegularTorusFrame

variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {O : Y.Opens} {V W : Over O.toScheme}

lemma inOpen (V : Over O.toScheme) :
    Set.range ((Over.map O.ι).obj V).hom ⊆ (O : Set Y) := by
  rintro _ ⟨x, rfl⟩
  exact (V.hom x).property

/-- View a lift over the open as a lift over the whole base. -/
def ambientLift (l : V ⟶ Over.mk (p ∣_ O)) : (Over.map O.ι).obj V ⟶ Over.mk p :=
  Over.homMk (l.left ≫ (p ⁻¹ᵁ O).ι) (by
    change (l.left ≫ (p ⁻¹ᵁ O).ι) ≫ p = V.hom ≫ O.ι
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc,
      show l.left ≫ (p ∣_ O) = V.hom from Over.w l])

theorem ambientLift_comp (f : W ⟶ V) (l : V ⟶ Over.mk (p ∣_ O)) :
    ambientLift (f ≫ l) = (Over.map O.ι).map f ≫ ambientLift l :=
  Over.OverMorphism.ext (Category.assoc _ _ _)

theorem exists_ambientLift (l : (Over.map O.ι).obj V ⟶ Over.mk p) :
    ∃ t : V ⟶ Over.mk (p ∣_ O), ambientLift t = l := by
  obtain ⟨t, ht, hl⟩ := (isPullback_morphismRestrict p O).exists_lift V.hom l.left (Over.w l).symm
  exact ⟨Over.homMk t ht, Over.OverMorphism.ext hl⟩

end RegularTorusFrame

local instance {Y Z : Scheme.{u}} {p : Z ⟶ Y} {O : Y.Opens} [QuasiCompact p] : QuasiCompact (Over.mk (p ∣_ O)).hom :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict p O).flip (inferInstance : QuasiCompact p)

local instance {Y Z : Scheme.{u}} {p : Z ⟶ Y} {O : Y.Opens} [Surjective p] : Surjective (Over.mk (p ∣_ O)).hom :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict p O).flip (inferInstance : Surjective p)

local instance {Y Z : Scheme.{u}} {p : Z ⟶ Y} {O : Y.Opens} [Etale (p ∣_ O)] : Flat (Over.mk (p ∣_ O)).hom :=
  inferInstanceAs (Flat (p ∣_ O))

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : GroupScheme X.left}
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {V U : Over (family X A).left} (hr : Set.range V.hom ⊆ (regularOpen X rs a : Set _))
  (l : V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))

variable {D : Type w} [Group D] {L : Type d} {M : Type u} [AddCommGroup M]
  {N : Type e} [AddCommGroup N] {R : RootDatum L M N} (δ : D →* R.Aut)

namespace UnitRestriction
open RegularTorusFrame

variable {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {J K : CommGroupScheme (family X A).left} {J₀ : CommGroupScheme C.left}
  (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  (iG : G →* SemidirectProduct R.weylGroup D (weylAction δ))
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ (iG g)).asIso.hom.left)
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (T₀ : RegularTorusChart rs π P J₀ M) (hT : T₀.RespectsDeck δ F α hπ)

local notation "O" => regularOpen X rs a
local notation "p" => ν ≫ Over.hom (splitCameralCover X P π a)
local notation "ρ" => MonoidHom.comp (cameralRepresentation δ) iG

/-- The product formula as a local homomorphism on the cover of the regular open. -/
def localNorm : LocalGroupHom ((GroupScheme.baseChange (O).ι).obj K.toGrp)
    ((GroupScheme.baseChange (O).ι).obj (centralizer X J₀ a).toGrp) (Over.mk (p ∣_ O)) where
  toFun {W} t :=
    (baseChangePointsEquiv (O).ι (centralizer X J₀ a).toGrp W).symm.toMonoidHom.comp
      ((E.normAt σ U₀ b R ρ T₀ (ofLift ν (inOpen W) (ambientLift t)) (ambientLift t)).comp
        (baseChangePointsEquiv (O).ι K.toGrp W).toMonoidHom)
  naturality {W W'} f t y := by
    apply (baseChangePointsEquiv (O).ι (centralizer X J₀ a).toGrp W').injective
    rw [baseChangePointsEquiv_naturality]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      baseChangePointsEquiv_naturality, ambientLift_comp]
    rw [ofLift_restrict ν (inOpen W), normAt_natural]

variable [Etale ((ν ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a)]
  (ht : DeckTransitive σ (regularOpen X rs a))

include hσ hT ht in
theorem localNorm_independent : (E.localNorm ν δ iG σ U₀ b T₀).IsIndependent := by
  intro W s t y
  simp only [localNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [E.normAt_eq ν (inOpen W) (ambientLift t) δ F α hπ iG σ hσ U₀ b T₀ hT ht (ambientLift s)]

variable [QuasiCompact (ν ≫ (splitCameralCover X P π a).hom)]
  [Surjective (ν ≫ (splitCameralCover X P π a).hom)]

/-- The descended group-scheme homomorphism on the regular open of the curve. -/
def openNorm : (GroupScheme.baseChange (O).ι).obj K.toGrp ⟶
    (GroupScheme.baseChange (O).ι).obj (centralizer X J₀ a).toGrp :=
  (E.localNorm ν δ iG σ U₀ b T₀).descend
    (E.localNorm_independent ν δ F α hπ iG σ hσ U₀ b T₀ hT ht)

theorem openNorm_points (W : Over (O).toScheme) (m : (Over.map (O).ι).obj W ⟶ Over.mk p)
    (y : W ⟶ ((GroupScheme.baseChange (O).ι).obj K.toGrp).X) :
    baseChangePointsEquiv (O).ι (centralizer X J₀ a).toGrp W
      (y ≫ (E.openNorm ν δ F α hπ iG σ hσ U₀ b T₀ hT ht).hom.hom) =
    E.normAt σ U₀ b R ρ T₀ (ofLift ν (inOpen W) m) m
      (baseChangePointsEquiv (O).ι K.toGrp W y) := by
  obtain ⟨t, rfl⟩ := exists_ambientLift m
  have hv := (E.localNorm ν δ iG σ U₀ b T₀).comp_value
    (E.localNorm_independent ν δ F α hπ iG σ hσ U₀ b T₀ hT ht) (𝟙 W) t y
  rw [Category.id_comp, Category.id_comp] at hv
  rw [openNorm, LocalGroupHom.comp_descend _
    (E.localNorm_independent ν δ F α hπ iG σ hσ U₀ b T₀ hT ht), hv]
  exact MulEquiv.apply_symm_apply _ _

variable (q : K ⟶ centralizer X J₀ a)
  (hq : (GroupScheme.baseChange (regularOpen X rs a).ι).map (CommGroupScheme.groupHom q) =
    E.openNorm ν δ F α hπ iG σ hσ U₀ b T₀ hT ht)

include hq in
theorem comp_eq_of_openNorm (y : V ⟶ K.X) :
    y ≫ (CommGroupScheme.groupHom q).hom.hom = E.normAt σ U₀ b R ρ T₀ (ofLift ν hr l) l y := by
  obtain ⟨W, ⟨⟩, u⟩ := V
  have he : ∃ f : W ⟶ (O).toScheme, f ≫ (O).ι = u := by
    have h : Set.range u ⊆ Set.range (O).ι := by rw [Scheme.Opens.range_ι]; exact hr
    exact ⟨IsOpenImmersion.lift (O).ι u h, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨f, hf⟩ := he
  subst u
  let t := Over.mk f
  let z := (baseChangePointsEquiv (O).ι K.toGrp t).symm y
  have hz : baseChangePointsEquiv (O).ι K.toGrp t z = y := MulEquiv.apply_symm_apply _ _
  have h : baseChangePointsEquiv (O).ι (centralizer X J₀ a).toGrp t
      (z ≫ ((GroupScheme.baseChange (O).ι).map (CommGroupScheme.groupHom q)).hom.hom) =
      baseChangePointsEquiv (O).ι K.toGrp t z ≫ (CommGroupScheme.groupHom q).hom.hom :=
    (Over.mapPullbackAdj (O).ι).homEquiv_naturality_right_symm _ _
  rw [hq, E.openNorm_points ν δ F α hπ iG σ hσ U₀ b T₀ hT ht t l, hz] at h
  exact h.symm

include hq in
/-- Any global extension on the curve has the required formula in the tautological frame. -/
theorem regularNorm_of_openNorm :
    (GroupScheme.baseChange (regularTest rs ν).hom).map (CommGroupScheme.groupHom q) =
      E.regularNormMap U₀ b R ρ T₀ σ := by
  apply hom_ext_points
  intro W y
  let S := regularTest rs ν
  apply (baseChangePointsEquiv S.hom (centralizer X J₀ a).toGrp W).injective
  have h : baseChangePointsEquiv S.hom (centralizer X J₀ a).toGrp W
      (y ≫ ((GroupScheme.baseChange S.hom).map (CommGroupScheme.groupHom q)).hom.hom) =
      baseChangePointsEquiv S.hom K.toGrp W y ≫ (CommGroupScheme.groupHom q).hom.hom :=
    (Over.mapPullbackAdj S.hom).homEquiv_naturality_right_symm _ _
  have hs : Set.range S.hom ⊆ (O : Set _) := by rintro _ ⟨z, rfl⟩; exact z.property
  have hw : Set.range ((Over.map S.hom).obj W).hom ⊆ (O : Set _) := by
    rintro _ ⟨z, rfl⟩
    exact hs ⟨W.hom z, rfl⟩
  rw [h, regularNormMap, splitNormMap_points]
  have he : tautological rs ν = ofLift ν hs (regularLift rs ν) := rfl
  rw [he, ← ofLift_restrict ν hs (regularLift rs ν) (testProjection S W) hw]
  exact E.comp_eq_of_openNorm ν hw _ δ F α hπ iG σ hσ U₀ b T₀ hT ht q hq _

end UnitRestriction
end Langlands.Ngo.Hitchin
