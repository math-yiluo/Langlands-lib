import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroKernel
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroVanishingReduction
import Langlands.Correspondence.Laumon.VanishingCyclesShift

/-!
# Comparison of the infinity-to-zero Fourier stalks

At `(∞,0')` the local closed pair maps to the finite Fourier chart point at source infinity.
For `K = j_!F[1]` the punctured restriction is the shifted lisse input. Weakly étale
exchange and the kernel identification compare the geometric degree `−1` global stalk
with the degree-one local stalk.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
namespace Langlands.Henniart.Laumon

/-! The restriction of `j_!F[1]` is computed with the default derived categories, those of
the bounded constructible complexes `zeroExtendedShift`. -/

section Restriction

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The derived pullback of a degree-zero lisse complex is represented by the degree-zero
complex of its lisse pullback. -/
def leftDerivedUpperStarLisseComplexIso {X Y : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : X ⟶ Y) (F : ProEtale.LisseSheaf ℓ Y) :
    L((g)^*⟦Λ⟧).obj (lisseComplex ℓ Y F).obj ≅ (lisseComplex ℓ X (F.upperStar ℓ g)).obj :=
  (leftDerivedUpperStarIsoMapDerivedCategory Λ g).app _ ≪≫
    ((CondensedRing.upperStar Λ g).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((adicUpperStarCompCondensedModIso ℓ g).symm.app F.obj)

/-- The underlying complex of a shifted bounded constructible complex is the shifted
underlying complex. -/
def boundedConstructibleShiftObjIso (X : Scheme.{u}) (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) : ((shiftFunctor _ n).obj K).obj ≅ (shiftFunctor _ n).obj K.obj :=
  ((boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)).ι.commShiftIso
    n).app K

/-- An isomorphism of lisse sheaves on the punctured infinity trait supplies the local
representative of the shifted extension by zero on the affine line. -/
def zeroExtendedShiftInfinityRepresentative
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
    (h : F.upperStar ℓ (puncturedEndToGm k .infinity) ≅ V) :
    LocalFourierRepresentative ℓ (zeroExtendedShift k ℓ F) V .infinityZero := by
  let j := openOverHom (fourierLine k) (gmOpen k)
  let g := puncturedEndToGm k .infinity
  let q := puncturedEndToLine k .infinity
  let K := zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F
  have : LocallyOfFiniteType (openOver (fourierLine k) (gmOpen k)).hom :=
    @locallyOfFiniteType_comp _ _ _ (gmOpen k).ι (fourierLine k).hom inferInstance
      (inferInstanceAs (LocallyOfFiniteType (fourierLine k).hom))
  have : QuasiCompact (openOver (fourierLine k) (gmOpen k)).hom :=
    @quasiCompact_comp _ _ _ (gmOpen k).ι (fourierLine k).hom inferInstance
      (inferInstanceAs (QuasiCompact (fourierLine k).hom))
  have : IsSeparated (openOver (fourierLine k) (gmOpen k)).hom :=
    MorphismProperty.comp_mem @IsSeparated (gmOpen k).ι (fourierLine k).hom inferInstance
      (inferInstanceAs (IsSeparated (fourierLine k).hom))
  let restriction := (boundedConstructibleUpperStarCompatibility Λ ℓ j).symm.app K ≪≫
    (boundedConstructible _).ι.mapIso
      (zeroExtendedLisseRestrictionIso k ℓ (fourierLine k) (gmOpen k) F)
  let pullbackIso :=
    (leftDerivedUpperStarCompOfEq Λ (puncturedEndToGm_comp_ι k .infinity)).app K.obj ≪≫
    L((g)^*⟦Λ⟧).mapIso restriction ≪≫
    leftDerivedUpperStarLisseComplexIso ℓ g F ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).functor.mapIso
        ((ObjectProperty.ι _).mapIso h))
  exact L((q)^*⟦Λ⟧).mapIso (boundedConstructibleShiftObjIso ℓ (fourierLine k).left K 1) ≪≫
    (L((q)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app K.obj ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso pullbackIso

end Restriction

end Langlands.Henniart.Laumon

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem endClosedPoint_comp_endTraitToChart (k : Type u) [Field k] (e : FourierEnd) :
    endClosedPoint k ≫ endTraitToChart k e =
      AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of k)) := by
  let r := (endResidue k).comp (endChartCoordinate k e)
  have hC : r.comp Polynomial.C = RingHom.id k := by
    ext c
    simp [r, endChartCoordinate, endResidue_endConstantHom]
  have hX : r Polynomial.X = 0 := by
    simp [r, endChartCoordinate, endResidue_endUniformizer]
  rw [endClosedPoint, endTraitToChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom r) ≫ (affineLine.isoSpecPolynomial k).inv = _
  refine (specMap_comp_isoSpecPolynomial_inv k (R := CommRingCat.of k) r).trans ?_
  rw [hC, hX, CommRingCat.ofHom_id, Spec.map_id]
  simp [AffineSpace.zeroSection]
  rfl

private theorem endClosedPoint_comp_endTraitToProjectiveLine_infinity
    (k : Type u) [Field k] :
    endClosedPoint k ≫ endTraitToProjectiveLine k .infinity =
      ProjectiveLine.infinity (Spec (.of k)) := by
  rw [endTraitToProjectiveLine, ← Category.assoc, endClosedPoint_comp_endTraitToChart,
    infinityChart_eq, ProjectiveLine.infinity]

private theorem projectiveLineInfinity_comp_map {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ProjectiveLine.infinity X ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) f =
      f ≫ ProjectiveLine.infinity Y := by
  have h (S : Scheme.{u}) :
      ProjectiveLine.infinity S =
        ProjectiveSpace.homOfSections (𝟙 S) (ProjectiveLine.pairSections 1 0)
          (ProjectiveLine.span_range_one_pairSections 0) :=
    ProjectiveLine.homOfVector_comp_infinityChart (𝟙 S) 0
  rw [h X, ProjectiveSpace.homOfSections_map, Category.id_comp, ProjectiveLine.infinity,
    ← Category.assoc, AffineSpace.zeroSection, AffineSpace.comp_homOfVector, Category.comp_id]
  simpa only [Function.comp_def, Pi.zero_apply, map_zero] using
    (ProjectiveLine.homOfVector_comp_infinityChart f 0).symm

set_option maxHeartbeats 400000 in
/-- The rational closed pair of the local `(∞,0')` chart maps to the point of the infinity
section of the global finite chart over the target origin. -/
theorem localFourierGlobalPoint_infinityZero (k : Type u) [Field k] :
    localFourierGlobalPoint k .infinityZero = finiteFourierInfinityPoint k (0 : k) := by
  have hsrc : localFourierClosedPoint k ≫ localFourierSource k = endClosedPoint k :=
    pullback.lift_fst _ _ _
  have hb : finiteFourierTargetTrait k k 0 ≫ (fourierLine k).hom = endTraitBase k :=
    LocalFourierPhase.globalTargetMap_over k .infinityZero
  have hL : localFourierGlobalPoint k .infinityZero ≫
      pullback.fst (LocalFourierPhase.globalProjection k .infinityZero)
        (LocalFourierPhase.globalTargetMap k .infinityZero) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2))
          (LocalFourierPhase.globalTarget k .infinityZero).hom =
      ProjectiveLine.infinity (Spec (.of k)) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (localFourierClosedPoint k ≫ ·)
      (localFourierGlobalChartMap_projective k _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ endTraitToProjectiveLine k _) hsrc).trans
      (endClosedPoint_comp_endTraitToProjectiveLine_infinity k)
  have hR : finiteFourierInfinityPoint k (0 : k) ≫
      pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k 0) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierLine k).hom =
      ProjectiveLine.infinity (Spec (.of k)) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (endClosedPoint k ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (finiteFourierTargetTrait k k 0 ≫ ·)
        (projectiveLineInfinity_comp_map (fourierLine k).hom))))).trans ?_
    refine (congrArg (endClosedPoint k ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ProjectiveLine.infinity (Spec (.of k))) hb))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ProjectiveLine.infinity (Spec (.of k))) (endClosedPoint_base k)).trans
        (Category.id_comp _))
  have hL₂ : localFourierGlobalPoint k .infinityZero ≫
      pullback.fst (LocalFourierPhase.globalProjection k .infinityZero)
        (LocalFourierPhase.globalTargetMap k .infinityZero) ≫
        LocalFourierPhase.globalProjection k .infinityZero =
      endClosedPoint k ≫ LocalFourierPhase.globalTargetMap k .infinityZero := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (localFourierClosedPoint k ≫ ·)
      (localFourierGlobalChartMap_target k _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (localFourierClosedPoint_chart k))
  have hR₂ : finiteFourierInfinityPoint k (0 : k) ≫
      pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k 0) ≫
        finiteFourierProjection k =
      endClosedPoint k ≫ finiteFourierTargetTrait k k 0 := by
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (endClosedPoint k ≫ ·) ?_
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (finiteFourierInfinity_comp k)).trans (Category.comp_id _))
  apply pullback.hom_ext
  · apply (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (fourierLine k).hom).hom_ext
    · exact (Category.assoc _ _ _).trans (hL.trans ((Category.assoc _ _ _).trans hR).symm)
    · exact (Category.assoc _ _ _).trans (hL₂.trans ((Category.assoc _ _ _).trans hR₂).symm)
  · exact (localFourierGlobalPoint_comp k .infinityZero).trans
      (finiteFourierInfinityPoint_comp k (0 : k)).symm

/-- The induced strict geometric point is the one used for the finite-origin rank formula. -/
theorem localFourierGlobalStrictPoint_infinityZero (k : Type u) [Field k] :
    localFourierGlobalStrictPoint k .infinityZero = finiteFourierInfinityStrictPoint k (0 : k) := by
  unfold localFourierGlobalStrictPoint finiteFourierInfinityStrictPoint
  simp only [localFourierGlobalPoint_infinityZero]
  rfl


set_option maxHeartbeats 300000 in
/-- The degree `−1` stalk at the source infinity on the finite-origin global chart is
isomorphic to the degree-one stalk defining the local transform at `(∞,0')`. -/
theorem localFourierInfinityZeroStalkComparison :
    LocalFourierInfinityZeroStalkComparisonStatement.{u} := by
  intro k _ _ ℓ _ _ ψ F V h
  obtain ⟨a⟩ := h
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let K := zeroExtendedShift k ℓ F
  let φ := LocalFourierPhase.infinityZero
  let g := localFourierGlobalChartMap k φ
  let f := localFourierChart k
  let ι := endStrictRingHom k
  let hg := localFourierGlobalChartMap_comp k φ
  let C := (localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)
  let B := finiteFourierChartKernel ℓ ψ (0 : k) K
  have : WeaklyEtale g := weaklyEtale_localFourierGlobalChartMap k φ
  obtain ⟨eP⟩ := nonempty_vanishingCyclesPullbackIso Λ (ι := ι) g hg B
  let comparison :=
    eP ≪≫
      vanishingCyclesIsoOfIso Λ (ι := ι) f
        (localFourierInfinityZeroKernelIso ℓ ψ K
          (zeroExtendedShiftInfinityRepresentative ℓ F V a)) ≪≫
      vanishingCyclesShiftIso Λ (ι := ι) f C 2
  have hPoint := (localFourierStrictPoint_comp k φ).trans
    (localFourierGlobalStrictPoint_infinityZero k)
  let stalkPullback := (leftDerivedUpperStarCompOfEq Λ hPoint).app
      (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K) ≪≫
    L((localFourierStrictPoint k)^*⟦Λ⟧).mapIso comparison
  let Γ := R((toSpecZ (Spec (.of (strictResidueRing k))))_*⟦Λ⟧) ⋙
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
  let stalkShift := Γ.mapIso stalkPullback ≪≫
    pointStalkShiftIso Λ f (vanishingCycles Λ (ι := ι) f C) (localFourierStrictPoint k) 2
  exact ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso stalkShift ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).app _⟩

end Langlands.Henniart.Laumon
