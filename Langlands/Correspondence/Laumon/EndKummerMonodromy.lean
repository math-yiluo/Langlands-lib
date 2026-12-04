import Langlands.Correspondence.Laumon.CharacterCoverMonodromy
import Langlands.Correspondence.Laumon.KummerRootMaps
import Langlands.Correspondence.Laumon.LocalTameFourier

/-!
# Field monodromy of the Kummer line on the punctured end trait

Evaluate the Kummer character summand at a root of the uniformizer. A Galois element
multiplying the root by `ζ₀ ^ a.val` acts on the line by `χ (-a)`.
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall
  CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ
set_option hygiene false in
local notation "𝔾" => (fourierPuncturedLine k).left
set_option hygiene false in
local notation "𝔮" => kummerCoverOver (fourierPuncturedLine k).left n (puncturedCoordinate k)
set_option hygiene false in
local notation "𝔡" =>
  kummerCoverTranslation (f := puncturedCoordinate k) (puncturedRootOfUnity_pow k n hζ₀)

section Generic

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

set_option hygiene false in
local notation "𝔵" => fieldGeometricPoint K Ω
set_option hygiene false in
local notation "𝔧" => (Scheme.ΓSpecIso (.of (AlgebraicClosure Ω))).inv.hom

omit [Fintype k] [IsSepClosure K Ω] in
/-- Global sections of `Spec` of a ring map, read through `Γ(Spec R, ⊤) ≅ R`. -/
private theorem specMap_ofHom_appTop_ΓSpecIso_inv {R R' : Type u} [CommRing R] [CommRing R']
    (g : R →+* R') (x : R) :
    (Spec.map (CommRingCat.ofHom g)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of R')).inv (g x) :=
  (congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g))).symm

omit [Fintype k] [IsSepClosure K Ω] in
private theorem fieldGeometricPoint_appTop_ΓSpecIso_inv (s : K) :
    (𝔵).appTop ((Scheme.ΓSpecIso (.of K)).inv s) = 𝔧 (algebraMap K (AlgebraicClosure Ω) s) := by
  rw [fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap,
    specMap_ofHom_appTop_ΓSpecIso_inv]

set_option maxHeartbeats 800000 in
/-- **Field monodromy of a pulled-back Kummer line.** Let `h' : Spec K ⟶ 𝔾_m` send the
coordinate to `t` and induce `c : k →+* K` on constants, and let `V` be a lisse sheaf whose
condensed model is `h'^*` of the `χ`-summand of the Kummer cover `uⁿ = x`. If `ϖ ^ n = t` in
the separable closure `Ω`, the stalk of `V` is a line, and a Galois element with
`σ ϖ = c (ζ₀ ^ a) ϖ` acts on it by `χ (-a)`. -/
theorem fieldMonodromy_kummer_of_root (c : k →+* K) (t : K) (h' : Spec (.of K) ⟶ 𝔾)
    (hc : h' ≫ (fourierPuncturedLine k).hom = Spec.map (CommRingCat.ofHom c))
    (ht : h'.appTop (puncturedCoordinate k) = (Scheme.ΓSpecIso (.of K)).inv t)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (V : LisseSheaf ℓ (Spec (.of K)))
    (α : (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj V.obj ≅
      (CondensedRing.upperStar Λ h').obj
        (image (condensedProjector Λ (ZMod n) 𝔮 𝔡 (condensedKummerCharacter ℓ χ)).asHom))
    (ϖ : Ω) (hϖ : ϖ ^ n = algebraMap K Ω t) :
    Module.finrank (PadicAlgCl ℓ) (LisseMonodromy.StalkSpace 𝔵 V) = 1 ∧
      ∀ (σ : Gal(Ω/K)) (a : ZMod n), σ ϖ = algebraMap K Ω (c (ζ₀ ^ a.val)) * ϖ →
        fieldMonodromy ℓ K Ω V σ = χ (-a) • LinearMap.id := by
  have hx := fieldGeometricPoint_appTop_ΓSpecIso_inv (K := K) (Ω := Ω)
  have hr : (𝔧 (algebraMap Ω (AlgebraicClosure Ω) ϖ)) ^ n = (𝔵 ≫ h').appTop (puncturedCoordinate k) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht, hx, ← map_pow, ← map_pow, hϖ,
      ← IsScalarTower.algebraMap_apply]
  let w := Scheme.kummerCoverLift (𝔵 ≫ h') _ hr
  have hw : w ≫ (𝔾).kummerCoverπ n (puncturedCoordinate k) = 𝔵 ≫ h' :=
    Scheme.kummerCoverLift_comp_π _ _ hr
  have hprim : IsPrimitiveRoot ((Scheme.pointRingHom (𝔵 ≫ h')).hom
      (puncturedRootOfUnity k ζ₀)) n :=
    kummerConstantRoot_isPrimitiveRoot (fourierPuncturedLine k) (𝔵 ≫ h') hζ₀
  have hn := kummerExponent_isUnit_section (fourierPuncturedLine k) hζ₀
  have hf : IsUnit (puncturedCoordinate k) := gmCoordinate_isUnit k
  have : Etale (𝔮).hom := (Scheme.kummerFiniteEtale hn hf).obj.prop
  have hAdj : IsIso ((CondensedRing.upperStar Λ (𝔮).hom).map
      (image.ι (condensedProjector Λ (ZMod n) 𝔮 𝔡 (condensedKummerCharacter ℓ χ)).asHom) ≫
      (CondensedRing.upperStarLowerStarAdjunction Λ (𝔮).hom).counit.app
        (condensedUnit Λ (𝔮).left)) :=
    isIso_character_coverAdjoint_over Λ 𝔮 (ZMod n)
      (kummerCoverAction (puncturedRootOfUnity_pow k n hζ₀)) (condensedKummerCharacter ℓ χ)
      (isUnit_kummerCharacterOrder (n := n) ℓ)
      (kummerCover_split (puncturedRootOfUnity_pow k n hζ₀) hn hf (𝔵 ≫ h') hprim)
  obtain ⟨hRank, hAction⟩ :=
    fieldMonodromy_characterCover 𝔮 (ZMod n) 𝔡 χ
      (kummerCoverTranslation_zero (puncturedRootOfUnity_pow k n hζ₀))
      (kummerCoverTranslation_add (puncturedRootOfUnity_pow k n hζ₀)) V h' α w hw hAdj
  have hz : (𝔵 ≫ h').appTop (puncturedRootOfUnity k ζ₀) =
      𝔧 (algebraMap K (AlgebraicClosure Ω) (c ζ₀)) := by
    rw [puncturedRootOfUnity, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      Category.assoc, hc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    erw [specMap_ofHom_appTop_ΓSpecIso_inv]
    exact hx (c ζ₀)
  refine ⟨hRank, fun σ a hσ => hAction σ a ?_⟩
  let g := (fieldGaloisSpecIso σ).hom
  change g ≫ w = w ≫ (𝔡 a).left
  apply Scheme.kummerCover_hom_ext
  · have hd : (𝔡 a).left ≫ (𝔾).kummerCoverπ n (puncturedCoordinate k) =
        (𝔾).kummerCoverπ n (puncturedCoordinate k) := Over.w (𝔡 a)
    rw [Category.assoc, Category.assoc, hd, hw, ← Category.assoc, fieldGaloisSpecIso_over]
  · have hβ : w.appTop (Scheme.kummerRootSection 𝔾 n (puncturedCoordinate k)) =
        𝔧 (algebraMap Ω (AlgebraicClosure Ω) ϖ) :=
      Scheme.kummerCoverLift_appTop_root _ _ hr
    have hda : (𝔡 a).left.appTop (Scheme.kummerRootSection 𝔾 n (puncturedCoordinate k)) =
        ((𝔾).kummerCoverπ n (puncturedCoordinate k)).appTop (puncturedRootOfUnity k ζ₀ ^ a.val) *
          Scheme.kummerRootSection 𝔾 n (puncturedCoordinate k) :=
      Scheme.kummerVadd_appTop_root _ (puncturedRootOfUnity_pow k n hζ₀) a.val
    have hπ : ∀ y, w.appTop (((𝔾).kummerCoverπ n (puncturedCoordinate k)).appTop y) =
        (𝔵 ≫ h').appTop y := fun y => by
      rw [← hw, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hβ, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, hda, map_mul, hβ, hπ]
    calc
      g.appTop (𝔧 (algebraMap Ω (AlgebraicClosure Ω) ϖ)) =
          𝔧 (algebraMap Ω (AlgebraicClosure Ω) (σ ϖ)) := by
        change (Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ : AlgebraicClosure Ω →+*
          AlgebraicClosure Ω))).appTop _ = _
        rw [specMap_ofHom_appTop_ΓSpecIso_inv]
        exact congrArg (Scheme.ΓSpecIso (.of (AlgebraicClosure Ω))).inv.hom
          (fieldGaloisLift_algebraMap K Ω σ ϖ)
      _ = _ := by
        rw [hσ]
        simp only [map_mul, map_pow, hz, ← IsScalarTower.algebraMap_apply]

end Generic

set_option hygiene false in
local notation "K" => endField k
set_option hygiene false in
local notation "Ω" => endGenericClosure k

/-- The monodromy of `endKummerSheaf` is the character of the uniformizer root with
the inverse sign from Galois pullback on sections. -/
theorem fieldMonodromy_endKummerSheaf_of_root (e : FourierEnd) (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ϖ : Ω) (hϖ : ϖ ^ n = algebraMap K Ω ((endUniformizer k e : endRing k) : K)) :
    Module.finrank (PadicAlgCl ℓ) (fieldMonodromyRepresentation ℓ K Ω
      (endKummerSheaf k ℓ n hζ₀ e χ)) = 1 ∧
      ∀ (σ : Gal(Ω/K)) (a : ZMod n),
        σ ϖ = algebraMap K Ω ((endRing k).subtype.comp (endConstantHom k) (ζ₀ ^ a.val)) * ϖ →
        fieldMonodromy ℓ K Ω (endKummerSheaf k ℓ n hζ₀ e χ) σ =
          χ (-a) • LinearMap.id := by
  let c : k →+* K := (endRing k).subtype.comp (endConstantHom k)
  let h' : Spec (.of K) ⟶ 𝔾 := endUniformizerToGm k e
  have hc : h' ≫ (fourierPuncturedLine k).hom = Spec.map (CommRingCat.ofHom c) :=
    gmSpecHom_comp_gmStructure c (Units.mk0 _ (endUniformizer_coe_ne_zero k e))
  have ht : h'.appTop (puncturedCoordinate k) =
      (Scheme.ΓSpecIso (.of K)).inv ((endUniformizer k e : endRing k) : K) :=
    gmSpecHom_appTop_gmCoordinate c (Units.mk0 _ (endUniformizer_coe_ne_zero k e))
  have hM : (adicSheafEquivCondensedMod ℓ 𝔾).functor.obj (kummerLisseSheaf k ℓ n hζ₀ χ).obj ≅
      image (condensedProjector Λ (ZMod n) 𝔮 𝔡 (condensedKummerCharacter ℓ χ)).asHom :=
    (adicSheafEquivCondensedMod ℓ 𝔾).counitIso.app (kummerLine k ℓ n hζ₀ χ) ≪≫
      eqToIso (kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ)
  have α : (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj
      (endKummerSheaf k ℓ n hζ₀ e χ).obj ≅ (CondensedRing.upperStar Λ h').obj
        (image (condensedProjector Λ (ZMod n) 𝔮 𝔡 (condensedKummerCharacter ℓ χ)).asHom) :=
    (adicUpperStarCompCondensedModIso ℓ h').app (kummerLisseSheaf k ℓ n hζ₀ χ).obj ≪≫
      (CondensedRing.upperStar Λ h').mapIso hM
  exact fieldMonodromy_kummer_of_root k ℓ n hζ₀ c _ h' hc ht χ _ α ϖ hϖ

end Langlands.Henniart.Laumon
