import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.ConstantFamilyFiniteSupport
import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.OpenClosed
import Langlands.Correspondence.Laumon.EndPointCharts
import WeilConjectures.AlgebraicGeometry.Affine.Trace.AffineTraceTower

/-!
# The strict special fibre of the local Fourier chart

The strict special fibre of the chart `T ×_k T' → T'` over the strict target trait is
`T ×_k s̄'`. Over the generic point `η` of the source trait `T` it is the open
`localFourierPuncturedSpecial`, the strict special fibre of `η ×_k T' → T'`; over the closed point
of `T` it is the single point `localFourierStrictPoint`. Both are base changes of the
corresponding points of `T` along the projection of the special fibre to `T`. They cover the
special fibre, so a cohomology sheaf there vanishes once its pullbacks to the open and to the
closed pair vanish.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The projection of the strict special fibre of the local chart to the source trait `T`. -/
abbrev localFourierSpecialToSource :
    strictChartSpecial (endStrictRingHom k) (localFourierChart k) ⟶ Spec (.of (endRing k)) :=
  ((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i ≫
    strictChartProjection (endStrictRingHom k) (localFourierChart k)) ≫ localFourierSource k

/-- The projection of the punctured special fibre `η ×_k s̄'` to the generic point `η` of the
source trait. -/
abbrev localFourierPuncturedSpecialToGeneric :
    strictChartSpecial (endStrictRingHom k)
        (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k) ⟶
      puncturedEnd k .infinity :=
  ((traitNearbyModel (endStrictRingHom k)
      (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k)).i ≫
    strictChartProjection (endStrictRingHom k)
      (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k)) ≫
    pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity)

/-- The punctured special fibre is the base change of the generic point `η → T` along the
projection of the special fibre to `T`. -/
theorem isPullback_localFourierPuncturedSpecial :
    IsPullback (localFourierPuncturedSpecial k) (localFourierPuncturedSpecialToGeneric k)
      (localFourierSpecialToSource k) (puncturedEndToTrait k .infinity) := by
  have A := isPullback_strictChartSpecialMap (endStrictRingHom k)
    (LocalFourierPhase.inclusion k .infinityZero) (f₂ := localFourierChart k) rfl
  have B := isPullback_strictChartMap (endStrictRingHom k)
    (LocalFourierPhase.inclusion k .infinityZero) (f₂ := localFourierChart k) rfl
  have C : IsPullback (LocalFourierPhase.inclusion k .infinityZero)
      (pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity))
      (localFourierSource k) (puncturedEndToTrait k .infinity) :=
    IsPullback.of_hasPullback _ _
  exact ((A.paste_horiz B.flip).paste_horiz C.flip).flip

/-- The map of the residue field of the strict target trait to the base field, as a morphism of
spectra. -/
abbrev strictResidueBase : Spec (.of (strictResidueRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))

/-- The special point of the strict target trait, followed by the target trait and its structure
map to `Spec k`, is the residue map `strictResidueBase`. -/
theorem strictTraitSpecialPoint_comp_endTraitBase :
    (strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k))) ≫
      endTraitBase k = strictResidueBase k := by
  rw [endTraitBase, strictTraitSpecialPoint, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The closed pair is the base change of the closed point of `T` along the projection of the
special fibre to `T`. -/
theorem isPullback_localFourierStrictPoint :
    IsPullback (localFourierStrictPoint k) (strictResidueBase k)
      (localFourierSpecialToSource k) (endClosedPoint k) := by
  have Sa := (IsPullback.of_hasPullback
    (strictChartStructure (endStrictRingHom k) (localFourierChart k))
    (strictTraitSpecialPoint k)).flip
  have Sb := (IsPullback.of_hasPullback (localFourierChart k)
    (Spec.map (CommRingCat.ofHom (endStrictRingHom k)))).flip
  have Sc := (IsPullback.of_hasPullback (endTraitBase k) (endTraitBase k)).flip
  have R := (Sa.paste_vert Sb).paste_vert Sc
  rw [strictTraitSpecialPoint_comp_endTraitBase] at R
  have hq : localFourierStrictPoint k ≫
      pullback.snd (strictChartStructure (endStrictRingHom k) (localFourierChart k))
        (strictTraitSpecialPoint k) = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have hO : IsPullback (localFourierStrictPoint k ≫
      pullback.snd (strictChartStructure (endStrictRingHom k) (localFourierChart k))
        (strictTraitSpecialPoint k)) (strictResidueBase k) (strictResidueBase k)
      (endClosedPoint k ≫ endTraitBase k) := by
    rw [hq, endClosedPoint_base]
    exact IsPullback.id_horiz _
  have hp : localFourierStrictPoint k ≫
      ((traitNearbyModel (endStrictRingHom k) (localFourierChart k)).i ≫
        strictChartProjection (endStrictRingHom k) (localFourierChart k)) ≫ localFourierSource k =
      strictResidueBase k ≫ endClosedPoint k := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ localFourierSource k)
      (rationalStrictChartPoint_i_projection k (localFourierClosedPoint k)
        (localFourierClosedPoint_chart k))).trans ((Category.assoc _ _ _).trans
      (congrArg (strictResidueBase k ≫ ·) (pullback.lift_fst _ _ _))))
  exact IsPullback.of_right hO hp R

/-- The closed pair and the punctured special fibre have complementary ranges in the strict
special fibre of the local chart. -/
theorem isCompl_range_localFourierStrictPoint_localFourierPuncturedSpecial :
    IsCompl (Set.range (localFourierStrictPoint k).base)
      (Set.range (localFourierPuncturedSpecial k).base) := by
  rw [range_base_of_isPullback (isPullback_localFourierStrictPoint k),
    range_base_of_isPullback (isPullback_localFourierPuncturedSpecial k)]
  exact (isCompl_endClosedPoint_puncturedEndToTrait k .infinity).preimage _

instance quasiCompact_localFourierPuncturedSpecial :
    QuasiCompact (localFourierPuncturedSpecial k) :=
  MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_localFourierPuncturedSpecial k).flip inferInstance

instance isClosedImmersion_localFourierStrictPoint :
    IsClosedImmersion (localFourierStrictPoint k) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_localFourierStrictPoint k).flip inferInstance

section Detection

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The cohomology sheaves of a derived pullback are the pullbacks of the cohomology sheaves: the
derived pullback of module objects is the levelwise exact pullback. -/
def homologyLeftDerivedUpperStarIso {Y Z : Scheme.{u}} (i : Y ⟶ Z) (q : ℤ) :
    L((i)^*⟦Λ⟧) ⋙ DerivedCategory.homologyFunctor _ q ≅
      DerivedCategory.homologyFunctor _ q ⋙ (i)^*⟦Λ⟧ :=
  Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory Λ i) _ ≪≫
    (Functor.mapDerivedCategoryHomologyFunctorIso _ q).symm

/-- A cohomology sheaf of a derived pullback vanishes if and only if the pullback of the
cohomology sheaf does; this is the direction from the former to the latter. -/
theorem isZero_upperStar_homology_of_isZero {Y Z : Scheme.{u}} (i : Y ⟶ Z)
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ n).obj (L((i)^*⟦Λ⟧).obj M))) :
    IsZero ((i)^*⟦Λ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj M)) := by
  have h' : IsZero ((L((i)^*⟦Λ⟧) ⋙ DerivedCategory.homologyFunctor _ n).obj M) := by
    rw [Functor.comp_obj]
    exact h
  have e := h'.of_iso ((homologyLeftDerivedUpperStarIso Λ i n).app M).symm
  rw [Functor.comp_obj] at e
  exact e

/-- **Cohomology sheaves on the special fibre of the local chart** vanish once their pullbacks to
the punctured special fibre and to the closed pair vanish. -/
theorem isZero_homology_of_localFourierSpecial
    (M : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) (localFourierChart k)))
        Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) (localFourierChart k)))))
    (n : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (L((localFourierPuncturedSpecial k)^*⟦Λ⟧).obj M)))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (L((localFourierStrictPoint k)^*⟦Λ⟧).obj M))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj M) :=
  isZero_of_isZero_upperStar_of_isCompl Λ (localFourierStrictPoint k)
    (localFourierPuncturedSpecial k)
    (isCompl_range_localFourierStrictPoint_localFourierPuncturedSpecial k) _
    (isZero_upperStar_homology_of_isZero Λ _ M n h₂)
    (isZero_upperStar_homology_of_isZero Λ _ M n h₁)

end Detection

section Support

/-- The map of strict special fibres induced by the map of charts of a phase. -/
abbrev localFourierGlobalSpecialMap (φ : LocalFourierPhase) :=
  strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
    (localFourierGlobalChartMap_comp k φ)

/-- The map of charts of a phase followed by the projection to the source projective line is the
source coordinate of the phase. -/
theorem localFourierGlobalChartMap_comp_sourceLine (φ : LocalFourierPhase) :
    localFourierGlobalChartMap k φ ≫ pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      localFourierSource k ≫ endTraitToProjectiveLine k φ.sourceEnd := by
  exact (pullback.lift_fst_assoc _ _ _ _).trans
    ((ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom).lift_fst _ _ _)

/-- The generic point of a source trait lands in `𝔾_m` inside the source projective line. -/
theorem puncturedEndToTrait_comp_endTraitToProjectiveLine_sourceEnd (φ : LocalFourierPhase) :
    puncturedEndToTrait k .infinity ≫ endTraitToProjectiveLine k φ.sourceEnd =
      puncturedEndToGm k φ.sourceEnd ≫ (gmOpen k).ι ≫ ProjectiveLine.affineChart (Spec (.of k)) := by
  cases φ
  · exact puncturedEndToTrait_comp_endTraitToProjectiveLine_zero k
  · exact puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity k
  · exact puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity k

/-- **The punctured special fibre lies over `𝔾_m`.** Its image in the special fibre of the global
chart of a phase maps to the source projective line through `𝔾_m`. -/
theorem localFourierPuncturedSpecial_comp_sourceLine (φ : LocalFourierPhase) :
    localFourierPuncturedSpecial k ≫ localFourierGlobalSpecialMap k φ ≫
        fourierChartSpecialToArithmetic (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      localFourierPuncturedSpecialToGeneric k ≫ puncturedEndToGm k φ.sourceEnd ≫
        (gmOpen k).ι ≫ ProjectiveLine.affineChart (Spec (.of k)) := by
  have hc : LocalFourierPhase.inclusion k .infinityZero ≫ localFourierSource k =
      pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        puncturedEndToTrait k .infinity :=
    pullback.condition
  change strictChartSpecialMap (endStrictRingHom k) (LocalFourierPhase.inclusion k .infinityZero)
        (f₂ := localFourierChart k) rfl ≫
      strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ) ≫
      pullback.fst (strictChartStructure (endStrictRingHom k) (φ.globalChart k))
        (strictTraitSpecialPoint k) ≫
      pullback.fst (φ.globalChart k) (Spec.map (CommRingCat.ofHom (endStrictRingHom k))) ≫
      pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
    pullback.fst (strictChartStructure (endStrictRingHom k)
        (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k))
        (strictTraitSpecialPoint k) ≫
      pullback.fst (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k)
        (Spec.map (CommRingCat.ofHom (endStrictRingHom k))) ≫
      pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) ≫
      puncturedEndToGm k φ.sourceEnd ≫ (gmOpen k).ι ≫ ProjectiveLine.affineChart (Spec (.of k))
  simp only [strictChartSpecialMap, strictChartMap, pullback.map, pullback.lift_fst_assoc,
    Category.assoc]
  have key := (congrArg (LocalFourierPhase.inclusion k .infinityZero ≫ ·)
    (localFourierGlobalChartMap_comp_sourceLine k φ)).trans
    (((reassoc_of% hc) (endTraitToProjectiveLine k φ.sourceEnd)).trans
      (congrArg (pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) ≫ ·)
        (puncturedEndToTrait_comp_endTraitToProjectiveLine_sourceEnd k φ)))
  exact congrArg (fun z ↦ pullback.fst (strictChartStructure (endStrictRingHom k)
      (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k))
      (strictTraitSpecialPoint k) ≫
    pullback.fst (LocalFourierPhase.inclusion k .infinityZero ≫ localFourierChart k)
      (Spec.map (CommRingCat.ofHom (endStrictRingHom k))) ≫ z) key

/-- **Vanishing through an open.** Let `W = s⁻¹(t(T))` for an open immersion `t`. If `g ≫ s`
factors through `t`, every point of `P` maps into `W`, so the pullback along `g` of a complex
that restricts to zero on `W` vanishes. -/
theorem isZero_leftDerivedUpperStar_of_comp_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {P Q R T : Scheme.{u}} (g : P ⟶ Q) (s : Q ⟶ R) (t : T ⟶ R) [IsOpenImmersion t]
    (h : P ⟶ T) (hgs : g ≫ s = h ≫ t)
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Q) Ab.{u + 1})
      (condensedRingObj Λ Q)))
    (hC : IsZero (L(((s ⁻¹ᵁ t.opensRange).ι)^*⟦Λ⟧).obj C)) :
    IsZero (L((g)^*⟦Λ⟧).obj C) := by
  have hr : Set.range g ⊆ Set.range (s ⁻¹ᵁ t.opensRange).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨h y, by rw [← Scheme.Hom.comp_apply, ← hgs, Scheme.Hom.comp_apply]⟩
  exact ((L((IsOpenImmersion.lift (s ⁻¹ᵁ t.opensRange).ι g hr)^*⟦Λ⟧)).map_isZero hC).of_iso
    ((leftDerivedUpperStarCompOfEq Λ (IsOpenImmersion.lift_fac _ g hr)).app C)

/-- The composite of the punctured special fibre with the special fibre of the global chart and
its source coordinate, written as a factorization through `𝔾_m`. -/
theorem localFourierPuncturedSpecial_comp_sourceLine' (φ : LocalFourierPhase) :
    (localFourierPuncturedSpecial k ≫ localFourierGlobalSpecialMap k φ) ≫
        (fourierChartSpecialToArithmetic (φ.globalProjection k) (φ.globalTargetMap k) ≫
          ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom) =
      (localFourierPuncturedSpecialToGeneric k ≫ puncturedEndToGm k φ.sourceEnd) ≫
        ((gmOpen k).ι ≫ ProjectiveLine.affineChart (Spec (.of k))) :=
  (Category.assoc _ _ _).trans ((localFourierPuncturedSpecial_comp_sourceLine k φ).trans
    (Category.assoc _ _ _).symm)

/-- For the phase `(∞,0')` the image of the punctured special fibre in the special fibre of the
finite chart factors through the affine part `A × A'` of the compactification. -/
theorem exists_localFourierPuncturedSpecial_comp_finiteAffine :
    ∃ h, (localFourierPuncturedSpecial k ≫ localFourierGlobalSpecialMap k .infinityZero) ≫
        fourierChartSpecialToArithmetic (finiteFourierProjection k)
          (finiteFourierTargetTrait k k 0) =
      h ≫ (fourierProjectionCompactification k).i := by
  let sq := affineTraceChart_isPullback (affineLine k ↘ Spec (.of k))
  let l := sq.lift ((localFourierPuncturedSpecialToGeneric k ≫
      puncturedEndToGm k LocalFourierPhase.infinityZero.sourceEnd) ≫ (gmOpen k).ι)
    ((localFourierPuncturedSpecial k ≫ localFourierGlobalSpecialMap k .infinityZero) ≫
      fourierChartSpecialToArithmetic (finiteFourierProjection k) (finiteFourierTargetTrait k k 0))
    ((Category.assoc _ _ _).trans
      ((localFourierPuncturedSpecial_comp_sourceLine' k .infinityZero).trans
        (Category.assoc _ _ _)).symm)
  refine ⟨l ≫ (fourierPlaneIsoRelativeLine k).inv, ?_⟩
  change _ = (l ≫ (fourierPlaneIsoRelativeLine k).inv) ≫ (fourierPlaneIsoRelativeLine k).hom ≫
    ProjectiveLine.affineChart (affineLine k)
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (sq.lift_snd _ _ _).symm

end Support

end Langlands.Henniart.Laumon
