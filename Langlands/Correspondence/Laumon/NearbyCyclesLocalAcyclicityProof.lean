import Langlands.Correspondence.Laumon.NearbyCyclesLocalAcyclicity
import Langlands.Correspondence.Laumon.NearbyGenericFibreIso
import Langlands.Correspondence.Laumon.StrictTargetTraitStructure
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationUniversal
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationClosedFiberComparison
import WeilConjectures.CategoryTheory.Right.RightDerivedSingleH0
import WeilConjectures.SixFunctors.Etale.Derived.Stalks.StrictLocalizationVanishing
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarEtaleOrigin
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.LowerStar

/-! # Local acyclicity and the vanishing of nearby cycles -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.Functor CategoryTheory.Obj ZeroObject

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- The strict localization of a strictly henselian spectrum at a geometric point over the
closed point projects isomorphically to the spectrum. -/
private theorem isIso_strictHenselizationStructuralMap_of_closed {A : Type u} [CommRing A]
    [IsStrictlyHenselianLocalRing A] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A))
    (hs : s (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint A) :
    IsIso (Scheme.strictHenselizationStructuralMap s) := by
  obtain ⟨a, ha, hpoint⟩ := Scheme.exists_hom_strictLocalization_of_isStrictlyHenselianLocalRing
    s (𝟙 _) s hs (Category.comp_id _)
  let ρ := Scheme.strictLocalizationToBase s
  have hleft : ρ ≫ a = 𝟙 _ := by
    apply Scheme.hom_strictLocalization_ext s (p₀ := Spec.map (Scheme.strictHenselizationEval s))
        (t := IsLocalRing.closedPoint Ω)
    · simp [ρ, Category.assoc, ha]
    · exact Scheme.spec_map_strictHenselizationEval_apply s _
    · rw [← Category.assoc, Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationToBase,
        hpoint, Category.comp_id]
  have hρ : IsIso (Scheme.strictLocalizationToBase s) := ⟨⟨a, hleft, ha⟩⟩
  rw [← Scheme.smallStrictHenselizationColimitIso_toBase s]
  exact IsIso.comp_isIso'
    (Scheme.Spec.mapIso (Scheme.smallStrictHenselizationColimitIso s).symm.op).isIso_hom hρ

private theorem isIso_strictHenselizationStructuralMap_strictChartPoint
    {k : Type u} [Field k] [Finite k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ strictChartSpecial ι f) :
    IsIso (Scheme.strictHenselizationStructuralMap
      (strictChartPoint ι f x ≫ strictChartStructure ι f)) := by
  apply isIso_strictHenselizationStructuralMap_of_closed
  let b := x ≫ pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)
  have he : strictChartPoint ι f x ≫ strictChartStructure ι f =
      b ≫ strictTraitSpecialPoint k := by
    simp only [strictChartPoint, b, Category.assoc, pullback.condition]
  rw [he]
  apply PrimeSpectrum.ext
  let z : PrimeSpectrum (strictResidueRing k) := b (IsLocalRing.closedPoint Ω)
  change Ideal.comap (strictResidue k) z.asIdeal =
    IsLocalRing.maximalIdeal (endStrictRing k)
  symm
  apply (IsLocalRing.maximalIdeal.isMaximal (endStrictRing k)).eq_of_le
  · exact (PrimeSpectrum.comap (strictResidue k) z).isPrime.ne_top
  · have hker : RingHom.ker (strictResidue k) = IsLocalRing.maximalIdeal (endStrictRing k) :=
      (Ideal.mk_ker (I := strictMaximalIdeal k)).trans (maximalIdeal_endStrictRing k).symm
    exact hker.symm.trans_le (Ideal.ker_le_comap (K := z.asIdeal) (strictResidue k))

/-- The fibre in the stalk formula and the variety of vanishing cycles are isomorphic over
`Y` when the strict localization of the base is the base itself. -/
private theorem exists_strictFibreIso {Y S U : Scheme.{u}} (g : Y ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Y)
    [IsIso (Scheme.strictHenselizationStructuralMap (x ≫ g))]
    {K : Type u} [Field K] [IsAlgClosed K] (η : Spec (.of K) ⟶ S)
    {j : U ⟶ Y} {r : U ⟶ Spec (.of K)} (hj : IsPullback j r g η) :
    let t := η ≫ inv (Scheme.strictHenselizationStructuralMap (x ≫ g))
    ∃ e : pullback j (Scheme.strictLocalizationToBase x) ≅ Etale.localAcyclicityFiber g x t,
      e.hom ≫ pullback.fst (Etale.localAcyclicityStrictMap g x) t ≫
        Scheme.strictHenselizationStructuralMap x = pullback.fst _ _ ≫ j := by
  let ρ := Scheme.strictLocalizationToBase x
  let a : Scheme.strictHenselizationScheme x ⟶ Scheme.strictLocalization x :=
    Spec.map (Scheme.smallStrictHenselizationColimitIso x).inv
  let ϕ := Scheme.strictHenselizationStructuralMap (x ≫ g)
  let d := Etale.localAcyclicityStrictMap g x
  let t := η ≫ inv ϕ
  have ha : a ≫ ρ = Scheme.strictHenselizationStructuralMap x :=
    Scheme.smallStrictHenselizationColimitIso_toBase x
  have hd : d ≫ ϕ = a ≫ ρ ≫ g := by
    rw [← Category.assoc, ha]
    exact (Etale.existsUnique_localAcyclicityStrictMap g x).choose_spec.1.1
  have haIso : IsIso a :=
    (Scheme.Spec.mapIso (Scheme.smallStrictHenselizationColimitIso x).symm.op).isIso_hom
  have hϕIso : IsIso ϕ := ‹IsIso (Scheme.strictHenselizationStructuralMap (x ≫ g))›
  have hs : IsPullback d a ϕ (ρ ≫ g) := IsPullback.of_vert_isIso ⟨hd⟩
  have hη : t ≫ ϕ = η := by simp [t]
  have hF := (IsPullback.of_hasPullback d t).paste_horiz hs.flip
  rw [hη] at hF
  have hW := (IsPullback.of_hasPullback j ρ).flip.paste_vert hj
  let e := hW.isoPullback ≪≫ hF.isoPullback.symm
  have hb : e.hom ≫ (pullback.fst d t ≫ a) = pullback.snd j ρ := by
    change (hW.isoPullback.hom ≫ hF.isoPullback.inv) ≫ (pullback.fst d t ≫ a) = _
    rw [Category.assoc, hF.isoPullback_inv_fst, hW.isoPullback_hom_fst]
  refine ⟨e, ?_⟩
  calc
    e.hom ≫ pullback.fst d t ≫ Scheme.strictHenselizationStructuralMap x =
        (e.hom ≫ (pullback.fst d t ≫ a)) ≫ ρ := by simp only [← ha, Category.assoc]
    _ = pullback.fst j ρ ≫ j := by rw [hb]; exact pullback.condition.symm

private theorem subsingleton_cohomology_of_locallyAcyclic {Y S U : Scheme.{u}} (g : Y ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Y)
    [IsIso (Scheme.strictHenselizationStructuralMap (x ≫ g))]
    {K : Type u} [Field K] [IsAlgClosed K] (η : Spec (.of K) ⟶ S)
    {j : U ⟶ Y} {r : U ⟶ Spec (.of K)} (hj : IsPullback j r g η)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hzero : IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj F))
    (hacyclic : Etale.IsLocallyAcyclicAtRelative g x F) (q : ℕ) :
    Subsingleton (Sheaf.H ((Etale.upperStar AddCommGrpCat.{u + 1}
      (pullback.fst j (Scheme.strictLocalizationToBase x) ≫ j)).obj F) q) := by
  let t := η ≫ inv (Scheme.strictHenselizationStructuralMap (x ≫ g))
  let p := pullback.fst j (Scheme.strictLocalizationToBase x) ≫ j
  let W := pullback j (Scheme.strictLocalizationToBase x)
  let Z := Etale.localAcyclicityFiber g x t
  let p' := pullback.fst (Etale.localAcyclicityStrictMap g x) t ≫
    Scheme.strictHenselizationStructuralMap x
  let F' := (Etale.upperStar AddCommGrpCat.{u + 1} p').obj F
  obtain ⟨e, he⟩ := exists_strictFibreIso g x η hj
  let c : (Etale.upperStar AddCommGrpCat.{u + 1} p).obj F ≅
      (Etale.upperStar AddCommGrpCat.{u + 1} e.hom).obj F' :=
    (Etale.upperStarComp AddCommGrpCat.{u + 1} e.hom p' p he.symm).app F
  let d := (DerivedCategory.singleFunctor _ 0).mapIso c ≪≫
    ((Etale.upperStar AddCommGrpCat.{u + 1} e.hom).mapDerivedCategorySingleFunctor 0).symm.app F'
  obtain ⟨E⟩ := Scheme.nonempty_sheafH_extDerivedIso W q
  let C := Etale.cohomology AddCommGrpCat.{u + 1} W (q : ℤ)
  let eH := E.app ((Etale.upperStar AddCommGrpCat.{u + 1} p).obj F) ≪≫ C.mapIso d ≪≫
    (DerivedCategory.homologyFunctor _ (q : ℤ)).mapIso
      ((Etale.upperStarCompRightDerivedGlobalSectionsIso AddCommGrpCat.{u + 1} e).app
        ((DerivedCategory.singleFunctor _ 0).obj F'))
  have hH : IsZero ((Etale.cohomology AddCommGrpCat.{u + 1} Z (q : ℤ)).obj
      ((DerivedCategory.singleFunctor _ 0).obj F')) := by
    obtain ⟨h₀, hpos⟩ := hacyclic K t
    obtain rfl | hq := Nat.eq_zero_or_pos q
    · exact (hzero.of_iso (asIso (Etale.localAcyclicityAlpha g x t F)).symm).of_iso
        ((Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).singleRightDerivedH0Iso F')
    · exact hpos q hq
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (hH.of_iso eH)

private theorem isZero_etaleNearbyStalk {Λ : Type (u + 1)} [CommRing Λ]
    {Y S U : Scheme.{u}} (g : Y ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Y)
    [IsIso (Scheme.strictHenselizationStructuralMap (x ≫ g))]
    {K : Type u} [Field K] [IsAlgClosed K] (η : Spec (.of K) ⟶ S)
    {j : U ⟶ Y} {r : U ⟶ Spec (.of K)} [jQC : QuasiCompact j] [jQS : QuasiSeparated j]
    (hj : IsPullback j r g η) (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (hzero : IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj ((Etale.sheafForget₂ Λ Y).obj F)))
    (hacyclic : Etale.IsLocallyAcyclicAtRelative g x ((Etale.sheafForget₂ Λ Y).obj F)) :
    IsZero ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) x)).obj
      ((R(Etale.lowerStar (ModuleCat.{u + 1} Λ) j)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) j).obj F)))) := by
  let F' := (Etale.upperStar (ModuleCat.{u + 1} Λ) j).obj F
  apply Etale.isZero_leftDerivedUpperStar_rightDerivedLowerStar_of_subsingleton_sheafH j x F'
  intro q
  let W := pullback j (Scheme.strictLocalizationToBase x)
  let a := pullback.fst j (Scheme.strictLocalizationToBase x)
  let H := (Etale.sheafForget₂ Λ Y).obj F
  let e := ((Etale.upperStarComp AddCommGrpCat.{u + 1} a j).app H) ≪≫
    (Etale.upperStar AddCommGrpCat.{u + 1} a).mapIso
      (asIso (Etale.upperStarForget₂Comparison Λ j F)) ≪≫
    asIso (Etale.upperStarForget₂Comparison Λ a F')
  have h := subsingleton_cohomology_of_locallyAcyclic g x η hj H hzero hacyclic q
  have hH : IsZero ((Sheaf.functorH.{u + 1} W.smallEtaleTopology q).obj
      ((Etale.upperStar AddCommGrpCat.{u + 1} (a ≫ j)).obj H)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr h
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    (hH.of_iso ((Sheaf.functorH.{u + 1} W.smallEtaleTopology q).mapIso e).symm)

private theorem algebraicTraitNearbyModel_isPullback
    {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    let η := Spec.map (CommRingCat.ofHom
      (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))
    IsPullback (algebraicTraitNearbyModel ι f).j (pullback.snd (strictChartGenericPoint ι f) η)
      (strictChartStructure ι f) (η ≫ strictTraitGenericPoint k) := by
  let η := Spec.map (CommRingCat.ofHom
    (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))
  exact (IsPullback.of_hasPullback (strictChartGenericPoint ι f) η).paste_horiz
    (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitGenericPoint k))

private theorem isZero_etaleNearbyRestriction {Λ : Type (u + 1)} [CommRing Λ]
    {k : Type u} [Field k] [Finite k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (V : (strictChartSpecial ι f).Opens)
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ V),
      IsZero ((Scheme.pointSmallEtale (strictChartPoint ι f (x ≫ V.ι) ≫
        strictChartProjection ι f)).sheafFiber.obj G) ∧
      Etale.IsLocallyAcyclicAtRelative (strictChartStructure ι f)
        (strictChartPoint ι f (x ≫ V.ι))
        ((Etale.sheafForget₂ Λ (strictChart ι f)).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) (strictChartProjection ι f)).obj G)))
    [jQC : QuasiCompact (algebraicTraitNearbyModel ι f).j]
    [jQS : QuasiSeparated (algebraicTraitNearbyModel ι f).j] :
    let M := algebraicTraitNearbyModel ι f
    IsZero ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) (V.ι ≫ M.i))).obj
      ((R(Etale.lowerStar (ModuleCat.{u + 1} Λ) M.j)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) M.j).obj
            ((Etale.upperStar (ModuleCat.{u + 1} Λ) (strictChartProjection ι f)).obj G))))) := by
  let M := algebraicTraitNearbyModel ι f
  let p := strictChartProjection ι f
  let g := strictChartStructure ι f
  let i := V.ι ≫ M.i
  let F := (Etale.upperStar (ModuleCat.{u + 1} Λ) p).obj G
  let H := (Etale.sheafForget₂ Λ (strictChart ι f)).obj F
  let D := (R(Etale.lowerStar (ModuleCat.{u + 1} Λ) M.j)).obj
    ((DerivedCategory.singleFunctor _ 0).obj ((Etale.upperStar (ModuleCat.{u + 1} Λ) M.j).obj F))
  let Q := (L(Etale.upperStar (ModuleCat.{u + 1} Λ) i)).obj D
  change IsZero Q
  have hj := algebraicTraitNearbyModel_isPullback ι f
  have : IsAlgClosed (algebraicGenericClosure k) :=
    (isAlgClosure_algebraicGenericClosure k).isAlgClosed
  have hiso : IsIso (0 : Q ⟶ 0) := by
    apply Etale.isIso_of_isIso_leftDerivedUpperStar_algClosurePoint_map Λ
    intro y
    let x := V.toScheme.algClosurePoint y
    let s := strictChartPoint ι f (x ≫ V.ι)
    have hs : s = x ≫ i := Category.assoc _ _ _
    have : IsIso (Scheme.strictHenselizationStructuralMap (s ≫ g)) :=
      isIso_strictHenselizationStructuralMap_strictChartPoint ι f (x ≫ V.ι)
    obtain ⟨hG, hacyclic⟩ := hV _ x
    let forgetMod := forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}
    let : PreservesColimitsOfSize.{u, u} forgetMod :=
      ModuleCat.forget₂PreservesColimitsOfSize.{u + 1, u + 1, u, u} Λ
    let e := ((Scheme.pointSmallEtale s).sheafFiberCompIso.{u, u, u + 1, u + 1, u + 1, u + 2, u + 2}
      forgetMod).app F ≪≫
      forgetMod.mapIso ((Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) p s).app G)
    have hzero : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj H) :=
      (forgetMod.map_isZero hG).of_iso e
    have hD := isZero_etaleNearbyStalk (jQC := jQC) (jQS := jQS) g s _ hj F hzero hacyclic
    change IsZero ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) s)).obj D) at hD
    have hQ : IsZero ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) x)).obj Q) :=
      hD.of_iso ((Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) x i s hs).app D).symm
    exact hQ.isIso (Functor.map_isZero _ (isZero_zero _)) _
  exact ((isIsoZero_iff_source_target_isZero Q 0).mp hiso).1

section Comparison

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

private def finiteEtalePullbackIso {Y Z : Scheme.{u}} (p : Z ⟶ Y)
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y))}
    {K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} T)))}
    (e : (finiteCoefficientDerivedEquivalence Y T).functor.obj B ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Y).mapDerivedCategory.obj K) :
    (finiteCoefficientDerivedEquivalence Z T).functor.obj
        (L((p)^*⟦Profinite.continuousMapRingObj T⟧).obj B) ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Z).mapDerivedCategory.obj
        ((L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) p)).obj K) :=
  let C := ModuleCat.{u + 1} (ULift.{u + 1} T)
  (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso p T).app B ≪≫
    (L(ProEtale.upperStar C p)).mapIso e ≪≫
    (derivedComparisonUpperStarUpperStarIso C p).app K

private def finiteEtalePullbackSingleIso {Y Z : Scheme.{u}} (p : Z ⟶ Y)
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y))}
    {G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} T))}
    (e : (finiteCoefficientDerivedEquivalence Y T).functor.obj B ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Y).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor _ 0).obj G)) :
    (finiteCoefficientDerivedEquivalence Z T).functor.obj
        (L((p)^*⟦Profinite.continuousMapRingObj T⟧).obj B) ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Z).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) p).obj G)) :=
  let C := ModuleCat.{u + 1} (ULift.{u + 1} T)
  finiteEtalePullbackIso T p e ≪≫
    (comparisonUpperStar C Z).mapDerivedCategory.mapIso
      ((Etale.leftDerivedUpperStarIsoMapDerivedCategory C p).app
        ((DerivedCategory.singleFunctor _ 0).obj G) ≪≫
        ((Etale.upperStar C p).mapDerivedCategorySingleFunctor 0).app G)

private def finiteEtalePushforwardIso {Y Z : Scheme.{u}} (j : Z ⟶ Y)
    [jQC : QuasiCompact j] [jQS : QuasiSeparated j]
    {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Z))}
    {K : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} T)))}
    (e : (finiteCoefficientDerivedEquivalence Z T).functor.obj B ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Z).mapDerivedCategory.obj K)
    (hK : DerivedCategory.TStructure.t.plus K) :
    (finiteCoefficientDerivedEquivalence Y T).functor.obj
        ((R((j)_*⟦Profinite.continuousMapRingObj T⟧)).obj B) ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Y).mapDerivedCategory.obj
        ((R(Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) j)).obj K) :=
  let C := ModuleCat.{u + 1} (ULift.{u + 1} T)
  ((finiteCoefficientDerivedLowerStarIso T j).app B).symm ≪≫
    (R(ProEtale.lowerStar C j)).mapIso e ≪≫
    rightDerivedLowerStarMapDerivedCategoryObjIso C j K hK

end Comparison

/-- Local acyclicity relative to a sheaf with zero stalks on the given open implies
the vanishing of the restriction of its finite-coefficient nearby cycles. -/
theorem locallyAcyclicNearbyVanishing : LocallyAcyclicNearbyVanishingStatement.{u} := by
  intro T _ _ _ _ _ k _ _ _ A _ ι X f G B hB V hV
  obtain ⟨eB⟩ := hB
  let Λ := Profinite.continuousMapRingObj.{u} T
  let C := ModuleCat.{u + 1} (ULift.{u + 1} T)
  let M := algebraicTraitNearbyModel ι f
  let p := strictChartProjection ι f
  let i := V.ι ≫ M.i
  have hAff : IsAffineHom M.j := by
    have := isAffineHom_isStableUnderBaseChange
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (algebraicTraitNearbyModel_isPullback ι f).flip (isAffineHom_of_isAffine _)
  have hQC : QuasiCompact M.j := inferInstance
  have hQS : QuasiSeparated M.j := inferInstance
  have hzero := isZero_etaleNearbyRestriction ι f G V hV (jQC := hQC) (jQS := hQS)
  let F := (Etale.upperStar C p).obj G
  let Fη := (Etale.upperStar C M.j).obj F
  let Kη := (DerivedCategory.singleFunctor _ 0).obj Fη
  have hη : DerivedCategory.TStructure.t.plus Kη :=
    ⟨0, inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj Fη).IsGE 0)⟩
  let Bnr := strictChartPullback Λ ι f B
  let Bη := L((M.j)^*⟦Λ⟧).obj Bnr
  let D := (R((M.j)_*⟦Λ⟧)).obj Bη
  have eNr := finiteEtalePullbackSingleIso T p eB
  have eη := finiteEtalePullbackSingleIso T M.j eNr
  have ePush := finiteEtalePushforwardIso T M.j (jQC := hQC) (jQS := hQS) eη hη
  have eV := finiteEtalePullbackIso T i ePush
  have hc : IsIso (nearbyGenericFibreComparison Λ ι f Bnr) :=
    isIso_nearbyGenericFibreComparison ι f Λ Bnr
  let eGen := L((V.ι)^*⟦Λ⟧).mapIso (asIso (nearbyGenericFibreComparison Λ ι f Bnr))
  let Φ := (finiteCoefficientDerivedEquivalence V.toScheme T).functor
  let ν := (comparisonUpperStar C V.toScheme).mapDerivedCategory
  let e := Φ.mapIso
    (eGen ≪≫ ((CondensedRing.leftDerivedUpperStarComp Λ V.ι M.i).app D).symm) ≪≫ eV
  apply IsZero.of_full_of_faithful_of_isZero Φ
  exact (ν.map_isZero hzero).of_iso e

end Langlands.Henniart.Laumon
