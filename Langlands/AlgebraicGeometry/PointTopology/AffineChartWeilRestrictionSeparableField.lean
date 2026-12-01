import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSmooth
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSelf
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionCoefficientIso
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionProduct
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionDiagonal
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionFiniteType
import Langlands.GroupScheme.ProductProperties
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Weil restriction along a finite separable field extension: properness and connectedness -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false

section Property

/-- The class of smooth, proper and geometrically connected morphisms of schemes. -/
abbrev smoothProperGeometricallyConnected : MorphismProperty Scheme.{u} :=
  @Smooth ⊓ @IsProper ⊓ @GeometricallyConnected

/-- Smooth, proper, geometrically connected morphisms are stable under composition. -/
instance smoothProperGeometricallyConnected_isStableUnderComposition :
    smoothProperGeometricallyConnected.{u}.IsStableUnderComposition where
  comp_mem f g hf hg := by
    have : Smooth f := hf.1.1
    have : Smooth g := hg.1.1
    have : IsProper f := hf.1.2
    have : IsProper g := hg.1.2
    have : GeometricallyConnected f := hf.2
    have : GeometricallyConnected g := hg.2
    exact ⟨⟨inferInstance, inferInstance⟩, GeometricallyConnected.comp f g⟩

/-- Identities are smooth, proper and geometrically connected. -/
instance smoothProperGeometricallyConnected_containsIdentities :
    smoothProperGeometricallyConnected.{u}.ContainsIdentities where
  id_mem X := by
    refine ⟨⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
    intro K _ x Y a b hp
    have : IsIso b := hp.isIso_snd_of_isIso
    exact b.homeomorph.connectedSpace_iff.mpr inferInstance

/-- Smooth, proper, geometrically connected morphisms are stable under base change. -/
instance smoothProperGeometricallyConnected_isStableUnderBaseChange :
    smoothProperGeometricallyConnected.{u}.IsStableUnderBaseChange :=
  inferInstance

/-- The property respects isomorphisms. -/
instance smoothProperGeometricallyConnected_respectsIso :
    smoothProperGeometricallyConnected.{u}.RespectsIso :=
  inferInstance

/-- Schemes over `S` with smooth, proper, geometrically connected structure morphism are closed
under binary products in `Over S`. -/
private instance smoothProperGeometricallyConnected_closedUnderBinary (S : Scheme.{u}) :
    (MorphismProperty.overObj smoothProperGeometricallyConnected.{u}
      (X := S)).IsClosedUnderBinaryProducts where
  limitsOfShape_le X h := by
    obtain ⟨p⟩ := h
    let Y := p.diag.obj ⟨WalkingPair.left⟩
    let Z := p.diag.obj ⟨WalkingPair.right⟩
    let c : BinaryFan Y Z := BinaryFan.mk (p.π.app ⟨WalkingPair.left⟩)
      (p.π.app ⟨WalkingPair.right⟩)
    have hc : IsLimit c :=
      (IsLimit.equivOfNatIsoOfIso (diagramIsoPair p.diag) _ _
        (by exact Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [c]))).1 p.isLimit
    exact (MorphismProperty.overObj smoothProperGeometricallyConnected).prop_of_iso
      (hc.conePointUniqueUpToIso (tensorProductIsBinaryProduct Y Z)).symm
      (Langlands.GroupScheme.prop_tensor_hom smoothProperGeometricallyConnected Y Z
        (p.prop_diag_obj ⟨WalkingPair.left⟩) (p.prop_diag_obj ⟨WalkingPair.right⟩))

/-- The apex of a limit fan, indexed by a finite type, of schemes over `S` whose structure
morphisms are smooth, proper and geometrically connected has the same property. -/
theorem smoothProperGeometricallyConnected_of_isLimit_fan {S : Scheme.{u}} {J : Type u}
    [Finite J] {f : J → Over S} {F : Fan f} (hF : IsLimit F)
    (h : ∀ j, smoothProperGeometricallyConnected (f j).hom) :
    smoothProperGeometricallyConnected F.pt.hom := by
  let : (MorphismProperty.overObj smoothProperGeometricallyConnected.{u}
      (X := S)).IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.mk'
  exact (MorphismProperty.overObj smoothProperGeometricallyConnected).prop_of_isLimit_fan hF h

/-- An isomorphism of schemes over `S` transports the property of being smooth, proper and
geometrically connected. -/
theorem smoothProperGeometricallyConnected_of_iso {S : Scheme.{u}} {X Y : Over S}
    (e : X ≅ Y) (h : smoothProperGeometricallyConnected Y.hom) :
    smoothProperGeometricallyConnected X.hom :=
  (MorphismProperty.overObj smoothProperGeometricallyConnected).prop_of_iso e.symm h

end Property

section SeparableField

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (L L' : Type u) [Field L] [Field L'] [Algebra L L'] [Module.Finite L L']
  [Algebra.IsSeparable L L']

/-- After base change to an algebraic closure `Ω` of `L`, the affine-chart Weil restriction of a
smooth, proper, geometrically connected `L'`-scheme becomes the product of the base changes of
that scheme along the finitely many `L`-embeddings of `L'` into `Ω`; hence it is smooth, proper
and geometrically connected over `Ω`. -/
theorem smoothProperGeometricallyConnected_affineChartWeilRestriction_baseChange
    (Y : Over (Spec (CommRingCat.of L'))) [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (hP : smoothProperGeometricallyConnected Y.hom)
    (hY : HasFiniteAffineNeighborhoods Y.left) :
    smoothProperGeometricallyConnected
      (ringBaseChange L (AlgebraicClosure L) (affineChartWeilRestriction L L' Y)).hom := by
  let Ω := AlgebraicClosure L
  -- First step: base change of the Weil restriction is the Weil restriction of the base change.
  let Y₁ : Over (Spec (CommRingCat.of (Ω ⊗[L] L'))) := ringBaseChange L' (Ω ⊗[L] L') Y
  have : LocallyOfFiniteType Y₁.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Y.hom (Spec.algebraMap L' (Ω ⊗[L] L'))))
  have : IsSeparated Y₁.hom :=
    inferInstanceAs (IsSeparated (pullback.snd Y.hom (Spec.algebraMap L' (Ω ⊗[L] L'))))
  have hP₁ : smoothProperGeometricallyConnected Y₁.hom :=
    smoothProperGeometricallyConnected.pullback_snd _ _ hP
  have hY₁ : HasFiniteAffineNeighborhoods Y₁.left :=
    hasFiniteAffineNeighborhoods_ringBaseChange L' (Ω ⊗[L] L') Y hY
  refine smoothProperGeometricallyConnected_of_iso
    (affineChartWeilRestrictionTensorBaseChangeIso L L' Ω Y hY) ?_
  -- Second step: the coefficient algebra `Ω ⊗[L] L'` is a finite product of copies of `Ω`.
  let ι := PrimeSpectrum (Ω ⊗[L] L')
  have : Algebra.FormallyEtale L L' := Algebra.FormallyEtale.of_isSeparable L L'
  have : Algebra.FormallyEtale Ω (Ω ⊗[L] L') := inferInstance
  have : Algebra.EssFiniteType Ω (Ω ⊗[L] L') := inferInstance
  let e : (Ω ⊗[L] L') ≃ₐ[Ω] (ι → Ω) :=
    Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (Ω ⊗[L] L')
  have : IsArtinianRing (Ω ⊗[L] L') := isArtinian_of_tower Ω inferInstance
  have : Finite ι := inferInstance
  refine smoothProperGeometricallyConnected_of_iso
    (affineChartWeilRestrictionCoefficientIso Ω (Ω ⊗[L] L') (ι → Ω) e Y₁ hY₁) ?_
  let Y₂ : Over (Spec (CommRingCat.of (ι → Ω))) := weilCoefficientTarget Ω (Ω ⊗[L] L') (ι → Ω) e Y₁
  have : LocallyOfFiniteType Y₂.hom :=
    inferInstanceAs (LocallyOfFiniteType
      (pullback.snd Y₁.hom (weilCoefficientSpecIso Ω (Ω ⊗[L] L') (ι → Ω) e).hom))
  have : IsSeparated Y₂.hom :=
    inferInstanceAs (IsSeparated
      (pullback.snd Y₁.hom (weilCoefficientSpecIso Ω (Ω ⊗[L] L') (ι → Ω) e).hom))
  have hP₂ : smoothProperGeometricallyConnected Y₂.hom :=
    smoothProperGeometricallyConnected.pullback_snd _ _ hP₁
  have hY₂ : HasFiniteAffineNeighborhoods Y₂.left :=
    hasFiniteAffineNeighborhoods_weilCoefficientTarget Ω (Ω ⊗[L] L') (ι → Ω) e Y₁ hY₁
  -- Third step: Weil restriction along `Ω → Ω^ι` is the product of the factor schemes.
  let B : ι → Type u := fun _ => Ω
  change smoothProperGeometricallyConnected
    (affineChartWeilRestrictionProductFan B Ω Y₂ hY₂).pt.hom
  refine smoothProperGeometricallyConnected_of_isLimit_fan
    (affineChartWeilRestrictionProductFanIsLimit B Ω Y₂ hY₂) fun i => ?_
  let Z := finiteProductFactorScheme B Y₂ i
  have : LocallyOfFiniteType Z.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd Y₂.hom (finiteProductSpecProjection B i)))
  have : IsSeparated Z.hom :=
    inferInstanceAs (IsSeparated (pullback.snd Y₂.hom (finiteProductSpecProjection B i)))
  have hPZ : smoothProperGeometricallyConnected Z.hom :=
    smoothProperGeometricallyConnected.pullback_snd _ _ hP₂
  have hZ : HasFiniteAffineNeighborhoods Z.left :=
    hasFiniteAffineNeighborhoods_finiteProductFactor B Y₂ hY₂ i
  -- Fourth step: Weil restriction along the identity extension is the scheme itself.
  exact smoothProperGeometricallyConnected_of_iso (affineChartWeilRestrictionSelfIso Ω Z hZ) hPZ

/-- The base change of `Spec L` to an algebraic closure is surjective, flat and quasi-compact. -/
theorem specAlgebraMap_algebraicClosure_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.algebraMap L (AlgebraicClosure L)) := by
  have h := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨⟨h.2, h.1⟩, inferInstance⟩

variable (Y : Over (Spec (CommRingCat.of L'))) [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]

/-- The affine-chart Weil restriction of a smooth, proper, geometrically connected scheme along
a finite separable field extension is proper. -/
theorem affineChartWeilRestriction_isProper (hP : smoothProperGeometricallyConnected Y.hom)
    (hY : HasFiniteAffineNeighborhoods Y.left) :
    IsProper (affineChartWeilRestriction L L' Y).hom := by
  have h := smoothProperGeometricallyConnected_affineChartWeilRestriction_baseChange L L' Y hP hY
  have : UniversallyClosed (affineChartWeilRestriction L L' Y).hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @UniversallyClosed) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (specAlgebraMap_algebraicClosure_fpqc L) h.1.2.toUniversallyClosed
  exact ⟨⟩

/-- The affine-chart Weil restriction of a smooth, proper, geometrically connected scheme along
a finite separable field extension is connected. -/
theorem affineChartWeilRestriction_connectedSpace
    (hP : smoothProperGeometricallyConnected Y.hom)
    (hY : HasFiniteAffineNeighborhoods Y.left) :
    ConnectedSpace (affineChartWeilRestriction L L' Y).left := by
  have h := smoothProperGeometricallyConnected_affineChartWeilRestriction_baseChange L L' Y hP hY
  let W := affineChartWeilRestriction L L' Y
  let t := Spec.algebraMap L (AlgebraicClosure L)
  have : GeometricallyConnected (pullback.snd W.hom t) := h.2
  have : ConnectedSpace ↥(pullback W.hom t) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd W.hom t)
  have : Surjective t := (specAlgebraMap_algebraicClosure_fpqc L).1.1
  have hs : Surjective (pullback.fst W.hom t) := inferInstance
  exact hs.surj.connectedSpace (pullback.fst W.hom t).continuous

end SeparableField

end Langlands.AlgebraicGeometry.PointTopology
