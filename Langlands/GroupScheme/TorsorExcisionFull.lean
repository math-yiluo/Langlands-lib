import Langlands.GroupScheme.TorsorExcisionCover
import Langlands.AlgebraicGeometry.NisnevichSquareGluing

/-! # Restriction to an elementary Nisnevich square is fully faithful -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D}

section Schemes

lemma covered_compl [IsOpenImmersion U.hom] (x : S) : x ∈ Set.range U.hom ∨
    x ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι := by
  by_cases h : x ∈ Set.range U.hom
  · exact .inl h
  · right
    rw [show Set.range (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι
        = _ from Scheme.IdealSheafData.range_subschemeι _,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact h

variable (s : Square i j)
include s

/-- Morphisms out of a scheme over `S` are determined over the two pieces of the square. -/
lemma Square.hom_ext {X Y : Scheme.{u}} (f : X ⟶ S) {a b : X ⟶ Y}
    (hU : pullback.fst f U.hom ≫ a = pullback.fst f U.hom ≫ b)
    (hD : pullback.fst f D.hom ≫ a = pullback.fst f D.hom ≫ b) : a = b := by
  have := s.opn
  have := s.et
  have := s.iso
  exact Langlands.AlgebraicGeometry.NisnevichSquare.hom_ext U.hom D.hom _ covered_compl f hU hD

/-- Morphisms out of a scheme over `S` glue from the two pieces of the square. -/
lemma Square.exists_glue {X Y : Scheme.{u}} (f : X ⟶ S) (a : Limits.pullback f U.hom ⟶ Y)
    (b : Limits.pullback f D.hom ⟶ Y)
    (h : pullback.fst (pullback.fst f U.hom) (pullback.fst f D.hom) ≫ a =
      pullback.snd (pullback.fst f U.hom) (pullback.fst f D.hom) ≫ b) :
    ∃ c : X ⟶ Y, pullback.fst f U.hom ≫ c = a ∧ pullback.fst f D.hom ≫ c = b := by
  have := s.opn
  have := s.et
  have := s.iso
  exact Langlands.AlgebraicGeometry.NisnevichSquare.exists_glue U.hom D.hom _ covered_compl f a b h

end Schemes

variable (G : GroupScheme S)

section Torsors

variable {T : Scheme.{u}}

@[reassoc]
lemma pullbackFunctor_map_fst (b : T ⟶ S) {P P' : FppfTorsor G} (m : P ⟶ P') :
    ((pullbackFunctor G b).map m).iso.hom.left ≫ pullback.fst P'.X.hom b =
      pullback.fst P.X.hom b ≫ m.iso.hom.left := by
  change ((Over.pullback b).map m.iso.hom).left ≫ pullback.fst P'.X.hom b = _
  simp

@[reassoc]
lemma pullback_iso_snd (b : T ⟶ S) {P P' : FppfTorsor G} (φ : P.pullback b ⟶ P'.pullback b) :
    φ.iso.hom.left ≫ Limits.pullback.snd P'.X.hom b = Limits.pullback.snd P.X.hom b :=
  Over.w φ.iso.hom

lemma pullback_iso_fst_hom (b : T ⟶ S) {P P' : FppfTorsor G}
    (φ : P.pullback b ⟶ P'.pullback b) :
    φ.iso.hom.left ≫ Limits.pullback.fst P'.X.hom b ≫ P'.X.hom =
      Limits.pullback.fst P.X.hom b ≫ P.X.hom := by
  rw [pullback.condition, pullback.condition, pullback_iso_snd_assoc]

/-- A morphism of torsors restricted along `b` transports points over `b` compatibly with a
morphism of the original schemes having the same projection. -/
lemma pullbackPointsEquiv_transport (b : T ⟶ S) {P P' : FppfTorsor G}
    (φ : P.pullback b ⟶ P'.pullback b) (c : P.X ⟶ P'.X)
    (hc : pullback.fst P.X.hom b ≫ c.left = φ.iso.hom.left ≫ pullback.fst P'.X.hom b)
    {Z : Over T} (x : Z ⟶ (P.pullback b).X) :
    P'.pullbackPointsEquiv b Z (x ≫ φ.iso.hom) = P.pullbackPointsEquiv b Z x ≫ c := by
  apply Over.OverMorphism.ext
  simp only [pullbackPointsEquiv_left, Over.comp_left, Category.assoc]
  rw [hc]

/-- Equivariance of `c` on points over `b`, from the equivariance of `φ`. -/
lemma equivariant_over (b : T ⟶ S) {P P' : FppfTorsor G}
    (φ : P.pullback b ⟶ P'.pullback b) (c : P.X ⟶ P'.X)
    (hc : pullback.fst P.X.hom b ≫ c.left = φ.iso.hom.left ≫ pullback.fst P'.X.hom b)
    {Z : Over T} (g : (Over.map b).obj Z ⟶ G.X) (x : (Over.map b).obj Z ⟶ P.X) :
    (g • x) ≫ c = g • (x ≫ c) := by
  obtain ⟨x', rfl⟩ := (P.pullbackPointsEquiv b Z).surjective x
  obtain ⟨g', rfl⟩ := (baseChangePointsEquiv b G Z).surjective g
  rw [← pullbackPointsEquiv_smul, ← pullbackPointsEquiv_transport G b φ c hc,
    ← pullbackPointsEquiv_transport G b φ c hc, φ.equivariant, pullbackPointsEquiv_smul]

/-- The test object `Z ×_S T` over `T`. -/
abbrev restrictTest (b : T ⟶ S) (Z : Over S) : Over T := Over.mk (pullback.snd Z.hom b)

/-- The projection from `Z ×_S T` to `Z`. -/
abbrev restrictTestMap (b : T ⟶ S) (Z : Over S) : (Over.map b).obj (restrictTest b Z) ⟶ Z :=
  Over.homMk (pullback.fst Z.hom b) pullback.condition

end Torsors

section Glue

variable {G} (s : Square i j)
include s

/-- A morphism of schemes over `S` between torsors is equivariant as soon as it restricts to
morphisms of torsors over the two pieces of the square. -/
lemma equivariant_of_pieces {P P' : FppfTorsor G} (c : P.X ⟶ P'.X)
    (φ : P.pullback U.hom ⟶ P'.pullback U.hom) (ψ : P.pullback D.hom ⟶ P'.pullback D.hom)
    (hU : pullback.fst P.X.hom U.hom ≫ c.left = φ.iso.hom.left ≫ pullback.fst P'.X.hom U.hom)
    (hD : pullback.fst P.X.hom D.hom ≫ c.left = ψ.iso.hom.left ≫ pullback.fst P'.X.hom D.hom)
    {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ P.X) : (g • x) ≫ c = g • (x ≫ c) := by
  apply Over.OverMorphism.ext
  apply s.hom_ext Z.hom
  · have h := equivariant_over G U.hom φ c hU (Z := restrictTest U.hom Z)
      (restrictTestMap U.hom Z ≫ g) (restrictTestMap U.hom Z ≫ x)
    have e₁ : restrictTestMap U.hom Z ≫ (g • x) ≫ c =
        ((restrictTestMap U.hom Z ≫ g) • (restrictTestMap U.hom Z ≫ x)) ≫ c := by
      rw [← Category.assoc, ModObj.comp_smul]
    have e₂ : restrictTestMap U.hom Z ≫ (g • (x ≫ c)) =
        (restrictTestMap U.hom Z ≫ g) • ((restrictTestMap U.hom Z ≫ x) ≫ c) := by
      rw [ModObj.comp_smul, Category.assoc]
    exact congrArg CommaMorphism.left (e₁.trans (h.trans e₂.symm))
  · have h := equivariant_over G D.hom ψ c hD (Z := restrictTest D.hom Z)
      (restrictTestMap D.hom Z ≫ g) (restrictTestMap D.hom Z ≫ x)
    have e₁ : restrictTestMap D.hom Z ≫ (g • x) ≫ c =
        ((restrictTestMap D.hom Z ≫ g) • (restrictTestMap D.hom Z ≫ x)) ≫ c := by
      rw [← Category.assoc, ModObj.comp_smul]
    have e₂ : restrictTestMap D.hom Z ≫ (g • (x ≫ c)) =
        (restrictTestMap D.hom Z ≫ g) • ((restrictTestMap D.hom Z ≫ x) ≫ c) := by
      rw [ModObj.comp_smul, Category.assoc]
    exact congrArg CommaMorphism.left (e₁.trans (h.trans e₂.symm))

omit s in
/-- The overlap identification of a restricted torsor commutes with the projections to the
torsor. -/
@[reassoc]
lemma restrictPatch_e_fst (P : FppfTorsor G) :
    ((restrictPatch G i j).obj P).e.iso.hom.left ≫
        projection G j ((restrictPatch G i j).obj P).Q ≫ pullback.fst P.X.hom D.hom =
      projection G i ((restrictPatch G i j).obj P).P ≫ pullback.fst P.X.hom U.hom := by
  have h := congrArg (fun m : (pullbackFunctor G U.hom ⋙ reindex G i).obj P ⟶
      (pullbackFunctor G K.hom).obj P => m.iso.hom.left ≫ pullback.fst P.X.hom K.hom)
    (restrictPatch_e_comparison G i j P)
  have hi : ((restrictComparison G i).hom.app P).iso.hom.left ≫ pullback.fst P.X.hom K.hom =
      projection G i ((restrictPatch G i j).obj P).P ≫ pullback.fst P.X.hom U.hom :=
    P.pullbackComparison_hom_fst U.hom i.left K.hom (Over.w i)
  have hj : ((restrictComparison G j).hom.app P).iso.hom.left ≫ pullback.fst P.X.hom K.hom =
      projection G j ((restrictPatch G i j).obj P).Q ≫ pullback.fst P.X.hom D.hom :=
    P.pullbackComparison_hom_fst D.hom j.left K.hom (Over.w j)
  change (((restrictPatch G i j).obj P).e.iso.hom.left ≫
    ((restrictComparison G j).hom.app P).iso.hom.left) ≫ _ = _ at h
  rw [Category.assoc, hj, hi] at h
  exact h

/-- A morphism of patches is compatible on the overlap of the two pieces of a torsor. -/
lemma overlap_compat {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') :
    pullback.fst (pullback.fst P.X.hom U.hom) (pullback.fst P.X.hom D.hom) ≫
        a.f.iso.hom.left ≫ pullback.fst P'.X.hom U.hom =
      pullback.snd (pullback.fst P.X.hom U.hom) (pullback.fst P.X.hom D.hom) ≫
        a.g.iso.hom.left ≫ pullback.fst P'.X.hom D.hom := by
  set v₁ := pullback.fst (pullback.fst P.X.hom U.hom) (pullback.fst P.X.hom D.hom)
  set v₂ := pullback.snd (pullback.fst P.X.hom U.hom) (pullback.fst P.X.hom D.hom)
  have hκ : (v₁ ≫ pullback.snd P.X.hom U.hom) ≫ U.hom = (v₂ ≫ pullback.snd P.X.hom D.hom) ≫ D.hom := by
    simp only [Category.assoc, ← pullback.condition]
    exact pullback.condition_assoc _
  set κ := s.pb.lift _ _ hκ
  have hν : v₁ ≫ ((restrictPatch G i j).obj P).P.X.hom = κ ≫ i.left := by
    rw [s.pb.lift_fst]
    rfl
  let ν : _ ⟶ ((reindex G i).obj ((restrictPatch G i j).obj P).P).X.left :=
    pullback.lift v₁ κ hν
  have hν₁ : ν ≫ projection G i ((restrictPatch G i j).obj P).P = v₁ := pullback.lift_fst _ _ _
  have hν₂ : ν ≫ ((restrictPatch G i j).obj P).e.iso.hom.left ≫
      projection G j ((restrictPatch G i j).obj P).Q = v₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, restrictPatch_e_fst, ← Category.assoc, hν₁]
      exact pullback.condition
    · have hν₃ : ν ≫ pullback.snd (P.pullback U.hom).X.hom i.left = κ := pullback.lift_snd _ _ _
      have hw := Over.w ((restrictPatch G i j).obj P).e.iso.hom
      change _ ≫ pullback.snd (P.pullback D.hom).X.hom j.left =
        pullback.snd (P.pullback U.hom).X.hom i.left at hw
      change ν ≫ ((restrictPatch G i j).obj P).e.iso.hom.left ≫
        pullback.fst (P.pullback D.hom).X.hom j.left ≫ pullback.snd P.X.hom D.hom = _
      rw [show pullback.fst (P.pullback D.hom).X.hom j.left ≫ pullback.snd P.X.hom D.hom =
        pullback.snd (P.pullback D.hom).X.hom j.left ≫ j.left from pullback.condition,
        reassoc_of% hw, reassoc_of% hν₃, s.pb.lift_snd]
  have hcomm := congrArg (fun m : (reindex G i).obj ((restrictPatch G i j).obj P).P ⟶
      (reindex G j).obj ((restrictPatch G i j).obj P').Q => m.iso.hom.left ≫
    projection G j ((restrictPatch G i j).obj P').Q ≫ pullback.fst P'.X.hom D.hom) a.comm
  change (((reindex G i).map a.f).iso.hom.left ≫ ((restrictPatch G i j).obj P').e.iso.hom.left) ≫
      _ = (((restrictPatch G i j).obj P).e.iso.hom.left ≫ ((reindex G j).map a.g).iso.hom.left) ≫
      _ at hcomm
  simp only [Category.assoc] at hcomm
  rw [restrictPatch_e_fst, reindex_map_projection_assoc, reindex_map_projection_assoc] at hcomm
  rw [← hν₁, ← hν₂, Category.assoc, hcomm]
  simp only [Category.assoc]

/-- The scheme map underlying the glued morphism of torsors. -/
lemma exists_glue_left {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') :
    ∃ c : P.X.left ⟶ P'.X.left,
      pullback.fst P.X.hom U.hom ≫ c = a.f.iso.hom.left ≫ pullback.fst P'.X.hom U.hom ∧
      pullback.fst P.X.hom D.hom ≫ c = a.g.iso.hom.left ≫ pullback.fst P'.X.hom D.hom :=
  s.exists_glue P.X.hom _ _ (overlap_compat s a)

/-- The glued morphism of schemes over `S`. -/
def glueMap {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') : P.X ⟶ P'.X :=
  Over.homMk (exists_glue_left s a).choose (by
    obtain ⟨hU, hD⟩ := (exists_glue_left s a).choose_spec
    apply s.hom_ext P.X.hom
    · rw [reassoc_of% hU]
      exact pullback_iso_fst_hom G U.hom a.f
    · rw [reassoc_of% hD]
      exact pullback_iso_fst_hom G D.hom a.g)

lemma glueMap_fst_U {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') :
    pullback.fst P.X.hom U.hom ≫ (glueMap s a).left =
      a.f.iso.hom.left ≫ pullback.fst P'.X.hom U.hom :=
  (exists_glue_left s a).choose_spec.1

lemma glueMap_fst_D {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') :
    pullback.fst P.X.hom D.hom ≫ (glueMap s a).left =
      a.g.iso.hom.left ≫ pullback.fst P'.X.hom D.hom :=
  (exists_glue_left s a).choose_spec.2

lemma glueMap_comp_inv {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') :
    glueMap s a ≫ glueMap s (inv a) = 𝟙 P.X := by
  apply Over.OverMorphism.ext
  apply s.hom_ext P.X.hom
  · rw [Over.comp_left, reassoc_of% glueMap_fst_U, glueMap_fst_U, Over.id_left,
      Category.comp_id, ← Category.assoc]
    change (a.f ≫ (inv a).f).iso.hom.left ≫ _ = _
    rw [← Patch.comp_f, IsIso.hom_inv_id]
    rfl
  · rw [Over.comp_left, reassoc_of% glueMap_fst_D, glueMap_fst_D, Over.id_left,
      Category.comp_id, ← Category.assoc]
    change (a.g ≫ (inv a).g).iso.hom.left ≫ _ = _
    rw [← Patch.comp_g, IsIso.hom_inv_id]
    rfl

/-- The morphism of torsors glued from a morphism of patches. -/
def glueHom {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') : P ⟶ P' where
  iso :=
    { hom := glueMap s a
      inv := glueMap s (inv a)
      hom_inv_id := glueMap_comp_inv s a
      inv_hom_id := by
        have := glueMap_comp_inv s (inv a)
        simpa only [IsIso.inv_inv] using this }
  equivariant g x := equivariant_of_pieces s (glueMap s a) a.f a.g (glueMap_fst_U s a)
    (glueMap_fst_D s a) g x

lemma map_glueHom {P P' : FppfTorsor G}
    (a : (restrictPatch G i j).obj P ⟶ (restrictPatch G i j).obj P') :
    (restrictPatch G i j).map (glueHom s a) = a := by
  apply Patch.Hom.ext
  · apply Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change ((pullbackFunctor G U.hom).map (glueHom s a)).iso.hom.left ≫ _ = _
      rw [pullbackFunctor_map_fst]
      exact glueMap_fst_U s a
    · exact (Over.w _).trans (Over.w a.f.iso.hom).symm
  · apply Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change ((pullbackFunctor G D.hom).map (glueHom s a)).iso.hom.left ≫ _ = _
      rw [pullbackFunctor_map_fst]
      exact glueMap_fst_D s a
    · exact (Over.w _).trans (Over.w a.g.iso.hom).symm

end Glue

/-- Restriction to the two pieces of an elementary Nisnevich square is faithful. -/
theorem faithful (s : Square i j) : (restrictPatch G i j).Faithful where
  map_injective {P P'} a b h := by
    apply Hom.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    apply s.hom_ext P.X.hom
    · rw [← pullbackFunctor_map_fst, ← pullbackFunctor_map_fst,
        show (pullbackFunctor G U.hom).map a = (pullbackFunctor G U.hom).map b from
          congrArg Patch.Hom.f h]
    · rw [← pullbackFunctor_map_fst, ← pullbackFunctor_map_fst,
        show (pullbackFunctor G D.hom).map a = (pullbackFunctor G D.hom).map b from
          congrArg Patch.Hom.g h]

/-- Restriction to the two pieces of an elementary Nisnevich square is full. -/
theorem full (s : Square i j) : (restrictPatch G i j).Full where
  map_surjective a := ⟨glueHom s a, map_glueHom s a⟩

end Langlands.GroupScheme.FppfTorsor.Excision
