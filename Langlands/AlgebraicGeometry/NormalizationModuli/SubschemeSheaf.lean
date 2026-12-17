import Langlands.AlgebraicGeometry.FiniteFlatSubschemeParameter
import Langlands.AlgebraicGeometry.Picard.RigidifiedClassesZariskiSheafGeneral
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_exists_comap_eq_of_openCover

/-! # Flat closed subschemes as a Zariski sheaf -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter Picard

variable {S : Scheme.{u}} (X : Over S) {T P : Over S}

/-- Ideal sheaves of flat locally finitely presented closed families. -/
abbrev FlatSubschemes (T : Over S) :=
  {I : (pullback X.hom T.hom).IdealSheafData // Flat (I.subschemeι ≫ pullback.snd X.hom T.hom) ∧
    LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom T.hom)}

/-- Formation of a flat closed family by pullback. -/
def FlatSubschemes.restrict (g : T ⟶ P) (I : FlatSubschemes X P) : FlatSubschemes X T := by
  have sq := (HilbertSchemeUniversalFamily.isPullback_comap (testMap X g) I.1).flip.paste_vert
    (testMap_isPullback X g)
  exact ⟨I.1.comap (testMap X g), MorphismProperty.of_isPullback (P := @Flat) sq I.2.1,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq I.2.2⟩

/-- The presheaf of flat locally finitely presented closed subschemes. -/
def subschemeFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := FlatSubschemes X T.unop
  map g := ↾(FlatSubschemes.restrict X g.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro I
    apply Subtype.ext
    change I.1.comap (testMap X (𝟙 T.unop)) = I.1
    rw [testMap_id, comap_id]
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro I
    apply Subtype.ext
    change I.1.comap (testMap X (h.unop ≫ g.unop)) =
      (I.1.comap (testMap X g.unop)).comap (testMap X h.unop)
    rw [testMap_comp, comap_comp]

lemma range_testMap (g : T ⟶ P) : Set.range (testMap X g) =
    pullback.snd X.hom P.hom ⁻¹' Set.range g.left := by
  rw [testMap, Scheme.Pullback.range_map]
  simp

/-- The inverse image cover with its domains expressed as changes of test. -/
def testCover (T : Over S) (𝒰 : T.left.OpenCover.{u}) : (pullback X.hom T.hom).OpenCover.{u} :=
  Scheme.Cover.mkOfCovers 𝒰.I₀ (fun i => pullback X.hom (𝒰.f i ≫ T.hom))
    (fun i => testMap X ((openCoverOver T 𝒰).f i)) (fun x => by
      let y := pullback.snd X.hom T.hom x
      refine ⟨𝒰.idx y, ?_⟩
      change x ∈ Set.range (testMap X ((openCoverOver T 𝒰).f (𝒰.idx y)))
      rw [range_testMap]
      exact 𝒰.covers y) (fun i => MorphismProperty.of_isPullback (P := @IsOpenImmersion)
        (testMap_isPullback X ((openCoverOver T 𝒰).f i)).flip (𝒰.map_prop i))

lemma flat_fp_of_testCover (T : Over S) (𝒰 : T.left.OpenCover.{u})
    (I : (pullback X.hom T.hom).IdealSheafData) (q : ∀ i, FlatSubschemes X ((openCoverOver T 𝒰).X i))
    (hq : ∀ i, I.comap ((testCover X T 𝒰).f i) = (q i).1) :
    Flat (I.subschemeι ≫ pullback.snd X.hom T.hom) ∧
    LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom T.hom) := by
  have H (i : 𝒰.I₀) : Flat (𝒰.pullbackHom (I.subschemeι ≫ pullback.snd X.hom T.hom) i) ∧
      LocallyOfFinitePresentation (𝒰.pullbackHom (I.subschemeι ≫ pullback.snd X.hom T.hom) i) := by
    let m := (openCoverOver T 𝒰).f i
    have sq := (HilbertSchemeUniversalFamily.isPullback_comap (testMap X m) I).flip.paste_vert
      (testMap_isPullback X m)
    have he : I.comap (testMap X m) = (q i).1 := hq i
    change Flat (pullback.snd _ m.left) ∧ LocallyOfFinitePresentation (pullback.snd _ m.left)
    rw [← sq.isoPullback_inv_snd]
    have hf := (q i).2
    rw [← he] at hf
    obtain ⟨h₁, h₂⟩ := hf
    exact ⟨inferInstance, inferInstance⟩
  have : IsZariskiLocalAtTarget @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  exact ⟨IsZariskiLocalAtTarget.of_openCover (P := @Flat) 𝒰 (fun i => (H i).1),
    IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFinitePresentation) 𝒰 (fun i => (H i).2)⟩

/-- Compatibility on test schemes gives compatibility on the family, by pulling
back along the graph of a point of the family. -/
lemma compatible_ideals {T₁ T₂ : Over S} (m₁ : T₁ ⟶ T) (m₂ : T₂ ⟶ T)
    (I₁ : (pullback X.hom T₁.hom).IdealSheafData) (I₂ : (pullback X.hom T₂.hom).IdealSheafData)
    (h : ∀ (U : Over S) (p : U ⟶ T₁) (q : U ⟶ T₂), p ≫ m₁ = q ≫ m₂ →
      I₁.comap (testMap X p) = I₂.comap (testMap X q))
    {V : Scheme.{u}} (a : V ⟶ pullback X.hom T₁.hom) (b : V ⟶ pullback X.hom T₂.hom)
    (e : a ≫ testMap X m₁ = b ≫ testMap X m₂) : I₁.comap a = I₂.comap b := by
  have hx := congrArg (· ≫ pullback.fst X.hom T.hom) e
  have ht := congrArg (· ≫ pullback.snd X.hom T.hom) e
  simp only [Category.assoc, testMap_fst, testMap_snd] at hx ht
  let U := Over.mk (a ≫ pullback.fst X.hom T₁.hom ≫ X.hom)
  let p : U ⟶ T₁ := Over.homMk (a ≫ pullback.snd X.hom T₁.hom)
    (by rw [Category.assoc, ← pullback.condition]; rfl)
  let q : U ⟶ T₂ := Over.homMk (b ≫ pullback.snd X.hom T₂.hom) (by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hx, Category.assoc]; rfl)
  let d : V ⟶ pullback X.hom U.hom := pullback.lift (a ≫ pullback.fst _ _) (𝟙 V) (by
    rw [Category.id_comp, Category.assoc]; rfl)
  have hp : d ≫ testMap X p = a := by
    apply pullback.hom_ext <;> simp only [d, Category.assoc, testMap_fst, testMap_snd,
      pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]
    rfl
  have hq : d ≫ testMap X q = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, testMap_fst, pullback.lift_fst, hx]
    · rw [Category.assoc, testMap_snd, pullback.lift_snd_assoc, Category.id_comp]; rfl
  have w : p ≫ m₁ = q ≫ m₂ := by
    apply Over.OverMorphism.ext
    change (a ≫ pullback.snd _ _) ≫ m₁.left = (b ≫ pullback.snd _ _) ≫ m₂.left
    rwa [Category.assoc, Category.assoc]
  rw [← hp, ← hq, comap_comp, comap_comp, h U p q w]

/-- Flat locally finitely presented closed subschemes are a Zariski sheaf
on the entire slice. -/
theorem subschemeFunctor_isSheaf :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S) (subschemeFunctor X) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  apply isSheaf_zariski_over_of_openCover
  intro T 𝒰
  apply (Presieve.isSheafFor_arrows_iff _ _).mpr
  intro q hq
  let L := openCoverOver T 𝒰
  let I (i : L.I₀) : (pullback X.hom (L.X i).hom).IdealSheafData := (q i).1
  obtain ⟨I₀, h₀⟩ := exists_comap_eq_of_openCover (testCover X T 𝒰) I (by
    intro i j V a b e
    exact compatible_ideals X (L.f i) (L.f j) (I i) (I j)
      (fun U p r w => congrArg Subtype.val (hq i j U p r w)) a b e)
  refine ⟨⟨I₀, flat_fp_of_testCover X T 𝒰 I₀ q h₀⟩, fun i => Subtype.ext (h₀ i), fun I' h' => ?_⟩
  apply Subtype.ext
  apply HilbertSchemeUniversalFamily.eq_of_comap_eq (testCover X T 𝒰).f
    (testCover X T 𝒰).iSup_opensRange
  intro i
  exact (congrArg Subtype.val (h' i)).trans (h₀ i).symm

end Langlands.AlgebraicGeometry.NormalizationModuli
