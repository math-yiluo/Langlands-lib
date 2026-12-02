import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompactCohomologyBaseChange
import Langlands.Correspondence.Laumon.LisseStalkDimension
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelPointTrace
import WeilConjectures.TraceFormula.PointFiberFunctor

/-!
# Weil compactly supported cohomology and the condensed point fibre

The degreewise dimensions of Weil compactly supported cohomology are those of
the condensed compactly supported direct image evaluated at the geometric point.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
-- The derived category of `ℚ̄_ℓ`-modules in the point fibre functor.
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem finrank_map_of_iso_biproduct
    {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
    {R : Type*} [Field R] (T : C ⥤ ModuleCat R) [T.Additive]
    {M U : C} (hU : Module.finrank R (T.obj U) = 1) {r : ℕ}
    (e : M ≅ ⨁ fun _ : Fin r ↦ U) : Module.finrank R (T.obj M) = r := by
  have : Module.Finite R (T.obj U) := Module.finite_of_finrank_eq_succ hU
  let eT := T.mapIso e ≪≫ T.mapBiproduct (fun _ : Fin r ↦ U) ≪≫
    ModuleCat.biproductIsoPi _
  rw [eT.toLinearEquiv.finrank_eq]
  change Module.finrank R (Fin r → T.obj U) = r
  rw [Module.finrank_pi_fintype]
  simp [hU]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `Module.finrank` of degree `n` cohomology after evaluating a condensed complex at a
separably closed point. -/
def pointFiberCohomologyFinrank
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    (M : Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) : ℕ :=
  Module.finrank (ULift.{u + 1} (PadicAlgCl ℓ))
    ((DerivedCategory.homologyFunctor.{u + 1}
      (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl ℓ))) n).obj
      ((pointFiberFunctor ℓ Ω).obj M))

/-- If the degree `n` cohomology object of a complex on the geometric point is free of rank
`r`, the point fibre functor has degree `n` cohomology of dimension `r`. -/
theorem finrank_pointFiberFunctor_homology_of_iso
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
    (M : Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) {r : ℕ}
    (e : (DerivedCategory.homologyFunctor _ n).obj M.obj ≅
      ⨁ fun _ : Fin r ↦ 𝟙_ (PointMod ℓ Ω)) :
    pointFiberCohomologyFinrank ℓ Ω M n = r := by
  have hPointUnit : Module.finrank (ULift.{u + 1} (PadicAlgCl ℓ))
      ((pointSections ℓ Ω).obj (𝟙_ (PointMod ℓ Ω))) = 1 :=
    (pointSectionsUnitIso ℓ Ω).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)
  exact ((Functor.mapDerivedCategoryHomologyFunctorIso (pointSections ℓ Ω) n).app
    M.obj).toLinearEquiv.finrank_eq.symm.trans
      (finrank_map_of_iso_biproduct (pointSections ℓ Ω) hPointUnit e)

private theorem finrank_adicSections_regular {Ω : Type u} [Field Ω] :
    Module.finrank (PadicAlgCl ℓ)
      (((adicSheafEquivCondensedMod ℓ (point Ω).left).inverse ⋙
        adicGlobalSectionsModule ℓ (point Ω).left).obj (𝟙_ (PointMod ℓ Ω))) = 1 := by
  let E := adicSheafEquivCondensedMod ℓ (point Ω).left
  let A := adicGlobalSectionsModule ℓ (point Ω).left
  let ei : E.inverse.obj (𝟙_ (PointMod ℓ Ω)) ≅ AdicSheaf.unit ℓ (point Ω).left :=
    E.inverse.mapIso (adicSheafEquivCondensedModUnitIso ℓ _).symm ≪≫ E.unitIso.symm.app _
  have : ConnectedSpace (point Ω).left := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))
  exact (A.mapIso ei).toLinearEquiv.finrank_eq.trans (finrank_globalSections_adicConstantSheaf _)

set_option maxHeartbeats 1500000 in
private def adicPullbackInverseIso {X Y : Scheme.{u}} (s : Y ⟶ X) :
    (adicSheafEquivCondensedMod ℓ X).inverse ⋙ (s)^*ᵃ[ℓ] ≅
      CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s ⋙
        (adicSheafEquivCondensedMod ℓ Y).inverse := by
  let EX := adicSheafEquivCondensedMod ℓ X
  let EY := adicSheafEquivCondensedMod ℓ Y
  let sA := (s)^*ᵃ[ℓ]
  let sC := CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s
  change EX.inverse ⋙ sA ≅ sC ⋙ EY.inverse
  exact (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ EY.unitIso ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft EX.inverse (adicUpperStarCompCondensedModIso ℓ s) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight EX.counitIso sC ≪≫ Functor.leftUnitor _) EY.inverse

set_option maxHeartbeats 1500000 in
/-- If the condensed pullback of the degree `n` cohomology object of `K` is free of rank `r`,
the geometric stalk of its adic cohomology sheaf has dimension `r`. -/
theorem finrank_geometricStalk_of_iso
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] (s : (point Ω).left ⟶ X)
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) {r : ℕ}
    (e : (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj
        ((DerivedCategory.homologyFunctor _ n).obj K.obj) ≅
      ⨁ fun _ : Fin r ↦ 𝟙_ (PointMod ℓ Ω)) :
    Module.finrank (PadicAlgCl ℓ)
        ((WeilCoefficients.toModuleCat ℓ).obj
          ((geometricStalkFunctor ℓ s).obj (curveCohomologySheaf ℓ X K n))) = r := by
  let A := adicGlobalSectionsModule ℓ (point Ω).left
  let E := adicSheafEquivCondensedMod ℓ (point Ω).left
  let H := (DerivedCategory.homologyFunctor _ n).obj K.obj
  change Module.finrank (PadicAlgCl ℓ) (A.obj (((s)^*ᵃ[ℓ]).obj
    ((adicSheafEquivCondensedMod ℓ X).inverse.obj H))) = r
  exact (A.mapIso ((adicPullbackInverseIso ℓ s).app H)).toLinearEquiv.finrank_eq.trans
    (finrank_map_of_iso_biproduct (E.inverse ⋙ A) (finrank_adicSections_regular ℓ) e)

set_option maxHeartbeats 5000000 in
private theorem schemeUpperStar_obj_obj {X Y : Scheme.{u}} (s : Y ⟶ X)
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ((schemeUpperStar ℓ s).obj K).obj =
      (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).leftDerivedFunctor.obj K.obj :=
  rfl

set_option maxHeartbeats 5000000 in
private def homologySchemeUpperStarIso {X Y : Scheme.{u}} (s : Y ⟶ X)
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj ((schemeUpperStar ℓ s).obj K).obj ≅
      (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj
        ((DerivedCategory.homologyFunctor _ n).obj K.obj) :=
  let F := CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s
  (DerivedCategory.homologyFunctor _ n).mapIso (eqToIso (schemeUpperStar_obj_obj ℓ s K)) ≪≫
    (F.leftDerivedFunctorHomologyFunctorIso n).symm.app K.obj

set_option maxHeartbeats 1500000 in
private theorem finrank_pointFiberFunctor_homology_of_free
    {X : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Fact (ringChar Ω).Prime]
    [Fact (ringChar Ω ≠ ℓ)] (s : (point Ω).left ⟶ X)
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) {r : ℕ}
    (e : (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj
        ((DerivedCategory.homologyFunctor _ n).obj K.obj) ≅
      ⨁ fun _ : Fin r ↦ 𝟙_ (PointMod ℓ Ω)) :
    pointFiberCohomologyFinrank ℓ Ω ((schemeUpperStar ℓ s).obj K) n =
      Module.finrank (PadicAlgCl ℓ)
        ((WeilCoefficients.toModuleCat ℓ).obj
          ((geometricStalkFunctor ℓ s).obj (curveCohomologySheaf ℓ X K n))) := by
  exact (finrank_pointFiberFunctor_homology_of_iso ℓ ((schemeUpperStar ℓ s).obj K) n
    (homologySchemeUpperStarIso ℓ s K n ≪≫ e)).trans
      (finrank_geometricStalk_of_iso ℓ s K n e).symm

private abbrev RationalMod (Y : Scheme.{u}) :=
  CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)

private def UpperStarHomologyFiniteFree {X Y : Scheme.{u}} (s : Y ⟶ X)
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) : Prop :=
  ∃ r : ℕ, Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj
      ((DerivedCategory.homologyFunctor _ n).obj K.obj) ≅
    ⨁ fun _ : Fin r ↦ 𝟙_ (RationalMod ℓ Y))

private theorem UpperStarHomologyFiniteFree.of_isFiniteFree {X Y : Scheme.{u}}
    (s : Y ⟶ X) (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (h : letI := Abelian.hasFiniteBiproducts (C := RationalMod ℓ Y)
      IsFiniteFree ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj
        ((DerivedCategory.homologyFunctor _ n).obj K.obj))) :
    UpperStarHomologyFiniteFree ℓ s K n :=
  h

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

set_option maxHeartbeats 5000000 in
private theorem isFiniteFree_upperStar_spec_homology
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X.left)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    letI := Abelian.hasFiniteBiproducts (C := CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of Ω))) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of Ω))))
    IsFiniteFree ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj
      ((DerivedCategory.homologyFunctor _ n).obj K.obj)) :=
  isFiniteFree_upperStar_homology ℓ (X := X) (instΩ := Field.toCommRing)
    (Field.toIsField Ω) IsField.isSepClosed_toField K n s

set_option maxHeartbeats 5000000 in
private theorem exists_upperStar_homology_iso_biproduct
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : (point Ω).left ⟶ X.left)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    UpperStarHomologyFiniteFree ℓ s K n :=
  let t : Spec (.of Ω) ⟶ X.left := s
  UpperStarHomologyFiniteFree.of_isFiniteFree ℓ t K n
    (isFiniteFree_upperStar_spec_homology ℓ (X := X) t K n)

set_option maxHeartbeats 3000000 in
/-- On a geometric point, the dimensions read from the condensed point fibre functor
agree with those of the native geometric stalks of the cohomology sheaves. -/
theorem finrank_pointFiberFunctor_homology
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Fact (ringChar Ω).Prime]
    [Fact (ringChar Ω ≠ ℓ)] (s : (point Ω).left ⟶ X.left)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    pointFiberCohomologyFinrank ℓ Ω ((schemeUpperStar ℓ s).obj K) n =
      Module.finrank (PadicAlgCl ℓ)
        ((WeilCoefficients.toModuleCat ℓ).obj
          ((geometricStalkFunctor ℓ s).obj (curveCohomologySheaf ℓ X.left K n))) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_upperStar_homology_iso_biproduct ℓ (X := X) s K n
  exact finrank_pointFiberFunctor_homology_of_free ℓ s K n e

section FiniteBase

omit [Fact (ringChar k).Prime] in
private theorem fourierBase_geometricPoint_eq (z : (fourierBase k).left.finitePoints) :
    (fourierBase k).hom.geometricFiberPointOfFinitePoint z ≫
        (fourierBase k).hom.geometricFiberProj = (Scheme.specAlgebraicClosure k).hom := by
  let f := (fourierBase k).hom
  let s : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) := (Scheme.specAlgebraicClosure k).hom
  let t := f.geometricFiberPointOfFinitePoint z
  have h : (t ≫ f.geometricFiberProj) ≫ f = s := calc
    _ = t ≫ (f.geometricFiberProj ≫ f) := Category.assoc _ _ _
    _ = t ≫ (f.geometricFiberToAlgebraicClosure ≫ s) :=
      congrArg (fun q ↦ t ≫ q) f.geometricFiber_condition
    _ = (t ≫ f.geometricFiberToAlgebraicClosure) ≫ s := (Category.assoc _ _ _).symm
    _ = s :=
      (congrArg (fun q ↦ q ≫ s)
        (f.geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure z)).trans
          (Category.id_comp _)
  exact (Category.comp_id _).symm.trans h

variable [Fintype k]

set_option maxHeartbeats 3000000 in
/-- On `Spec k`, the Weil compact-support dimension is the cohomology dimension of the
condensed point fibre at `Spec k̄`. -/
theorem compactCohomologyDimension_fourierBase_pointFiber
    (M : Dᵇc((fourierBase k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    letI : Fact (ringChar (AlgebraicClosure k)).Prime :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    letI : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    compactCohomologyDimension k ℓ (fourierBase k) M n =
      pointFiberCohomologyFinrank ℓ (AlgebraicClosure k)
        ((schemeUpperStar ℓ (Scheme.specAlgebraicClosure k).hom).obj M) n := by
  let z : (fourierBase k).left.finitePoints := ⟨_, closedPoint_mem_finitePoints (K := k)⟩
  rw [compactCohomologyDimension_fourierBase k ℓ M n z,
    stalkDimension_eq_finrank_geometricStalkFunctor, fourierBase_geometricPoint_eq z]
  exact (finrank_pointFiberFunctor_homology ℓ (X := fourierBase k)
    (Scheme.specAlgebraicClosure k).hom M n).symm

/-- The condensed compact-support push to `Spec k`, evaluated at `Spec k̄`, computes
the Weil compact-support dimension in each degree. -/
theorem compactCohomologyDimension_pointFiber_lowerShriek
    (a : X ⟶ fourierBase k) [IsSeparated a.left] [LocallyOfFiniteType a.left] [QuasiCompact a.left]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    letI : Fact (ringChar (AlgebraicClosure k)).Prime :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    letI : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    compactCohomologyDimension k ℓ X K n =
      pointFiberCohomologyFinrank ℓ (AlgebraicClosure k)
        ((schemeUpperStar ℓ (Scheme.specAlgebraicClosure k).hom).obj
          ((boundedConstructibleLowerShriek ℓ a).obj K)) n :=
  (compactCohomologyDimension_lowerShriek ℓ a K n).symm.trans
    (compactCohomologyDimension_fourierBase_pointFiber ℓ _ n)

end FiniteBase

end Langlands.Henniart.Laumon
