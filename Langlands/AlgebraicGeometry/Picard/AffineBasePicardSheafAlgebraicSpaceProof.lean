import Langlands.AlgebraicGeometry.Picard.AffineBasePicardSheafAlgebraicSpaceStatement
import Langlands.AbelianScheme.AffineUnitScheme
import Langlands.AlgebraicGeometry.Picard.ProperFlatFiniteTypeModel
import Langlands.AlgebraicGeometry.Picard.StackAtlasBaseChange
import Langlands.AlgebraicGeometry.Picard.FiniteTypePicardStackAtlasProof
import Langlands.AlgebraicGeometry.Picard.SmoothAutomorphismEtaleAtlasProof
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected

/-! # Constructing the Picard algebraic space over an affine base -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace Langlands.AlgebraicGeometry.Picard

open AlgebraicSpace Langlands.AbelianScheme

/-- Universal pullback on global functions identifies the automorphisms of a relative
line bundle with the smooth multiplicative group over the test scheme. -/
theorem hasSmoothRelativeAutomorphismSchemes_of_geometricallyReducedConnected
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f] :
    PicardGroupoid.HasSmoothRelativeAutomorphismSchemes f := by
  let project (T : Over (Spec (.of R))) := ((relativeProjection f).app T).appTop
  have projectIsIso (T : Over (Spec (.of R))) : IsIso (project T) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
      (pullback.fst T.hom f) ⊤
  let pullUnit (T : Over (Spec (.of R))) :=
    Units.map (project T).hom.toMonoidHom
  have pullUnitBijective (T : Over (Spec (.of R))) : Function.Bijective (pullUnit T) := by
    let := projectIsIso T
    exact (Units.mapEquiv
      (asIso (project T)).commRingCatIsoToRingEquiv.toMulEquiv).bijective
  let U := multiplicativeGroupOver R
  let unit : RelativeGlobalUnits.sections f U := pullUnit U (coordinateUnit R)
  have unitNaturality (T : Over (Spec (.of R))) (j : T ⟶ U) :
      RelativeGlobalUnits.restriction f j unit =
      pullUnit T (Units.map j.left.appTop.hom.toMonoidHom (coordinateUnit R)) := by
    apply Units.ext
    have h := congrArg Scheme.Hom.appTop ((relativeProjection f).naturality j)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
    exact congrArg (fun m ↦ m (coordinateUnit R : Γ(U.left, ⊤))) h
  let e := RelativeGlobalUnits.fromUniversalUnitIsoOfAffine f U unit fun T _ => by
    have h : Function.Bijective (fun j : T ⟶ U ↦ RelativeGlobalUnits.restriction f j unit) := by
      simp_rw [unitNaturality]
      exact (pullUnitBijective T).comp (coordinateUnit_pullback_bijective T)
    constructor
    · intro a b hab
      exact ULift.ext (h.1 (congrArg ULift.down hab))
    · intro s
      obtain ⟨j, hj⟩ := h.2 s.down
      exact ⟨⟨j⟩, ULift.ext hj⟩
  exact PicardGroupoid.hasSmoothRelativeAutomorphismSchemes_of_unitScheme f U e
    (multiplicativeGroupOver_smooth R)

/-- Descending a proper flat family to a finite type base over `ℤ` gives a smooth
atlas of its Picard stack which is locally of finite type over the original base. -/
theorem hasLocallyFiniteTypeSmoothSchemeAtlas_of_affineBase
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    PicardGroupoid.HasLocallyFiniteTypeSmoothSchemeAtlas f := by
  obtain ⟨R₀, _, _, _, X₀, f₀, π, hp, hf, hpb⟩ := hasProperFlatFiniteTypeModel f
  exact PicardGroupoid.hasLocallyFiniteTypeSmoothSchemeAtlas_of_isPullback hpb
    (finiteTypePicardStackAtlas R₀ (Over.mk f₀) hp hf)

/-- The actual fppf Picard functor is an algebraic space with a locally finite
type atlas for proper flat finitely presented families over an affine base with
geometrically reduced and connected fibres. -/
theorem affineBasePicardSheafAlgebraicSpace :
    AffineBasePicardSheafAlgebraicSpaceStatement.{u} := by
  intro R _ X f hProper hFlat hFP hRed hConn
  let := hProper
  let := hFlat
  let := hFP
  let := hRed
  let := hConn
  obtain ⟨hDiag, hAtlas⟩ := smoothAutomorphismEtaleAtlas _ _ f
    (lineBundleFpqcStack.2 _ _ f) (hasLocallyFiniteTypeSmoothSchemeAtlas_of_affineBase f)
    (hasSmoothRelativeAutomorphismSchemes_of_geometricallyReducedConnected f)
  have hSheaf := etaleAtlasFppfSheaf _ _
    (RelativePicard.etaleClassSheaf f).property hDiag
    (by obtain ⟨U, a, ha, hs, _⟩ := hAtlas; exact ⟨U, a, ha, hs⟩)
  let e := RelativePicard.etaleFppfClassPresheafIso f hSheaf ≪≫
    (picardFunctorIsoClassSheafPresheaf f).symm
  obtain ⟨U, a, ha, hs, hlft⟩ := exists_locallyFiniteType_atlas_of_iso e hAtlas
  exact ⟨⟨hasRepresentableDiagonal_of_iso e hDiag, U, a, ha, hs⟩, U, a, ha, hs, hlft⟩

end Langlands.AlgebraicGeometry.Picard
