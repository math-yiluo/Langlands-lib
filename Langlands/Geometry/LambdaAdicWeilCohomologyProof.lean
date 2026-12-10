import Langlands.Geometry.LambdaAdicWeilCompactCohomology

/-! # Frobenius on the cohomology of a proper geometric fibre -/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization EtaleDerivedSections EtaleSmoothProperPurity
open scoped CategoryTheory.Obj

universe u wX wY wR

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

local instance moduleHasDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] [IsProper (geometricFibre k X₀).base.hom]

local notation "Xbar" => geometricFibre k X₀
local notation "kbar" => AlgebraicClosure k
local notation "R!" => boundedConstructibleLowerShriek ℓ (toPoint (SeparatedFiniteType.base Xbar))
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
set_option quotPrecheck false in
local notation "π" => (toPoint (SeparatedFiniteType.base Xbar)).left
set_option quotPrecheck false in
local notation "Rπ" => (lowerStar Λ π).rightDerivedFunctor
local notation "cπ" =>
  boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint (SeparatedFiniteType.base Xbar))

/-- Proper pullback followed by the Weil structure, before taking a cohomological grade. -/
def compactWeilFrobenius (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base) [IsProper f.left]
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (R!).obj (derivedCarrier F hF) ⟶ (R!).obj (derivedCarrier F hF) :=
  proEtalePullback ℓ f (derivedCarrier F hF) ≫ (R!).map (derivedFrobeniusIso F hF j f hf).hom

private theorem compactWeilFrobenius_ambient (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base) [IsProper f.left]
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (compactWeilFrobenius F hF j f hf).hom ≫ ((cπ).hom.app (derivedCarrier F hF)).hom =
      ((cπ).hom.app (derivedCarrier F hF)).hom ≫
        (derivedPointPullback ℓ f.left π π (congrArg CommaMorphism.left (comp_toPoint f))).app
          (derivedCarrier F hF).obj ≫ (Rπ).map (derivedFrobeniusIso F hF j f hf).hom.hom := by
  let K := derivedCarrier F hF
  let a := (derivedFrobeniusIso F hF j f hf).hom
  have hn := congrArg (fun m ↦ m.hom) ((cπ).hom.naturality a)
  change ((R!).map a).hom ≫ ((cπ).hom.app K).hom =
    ((cπ).hom.app ((ordinaryPullback ℓ f).obj K)).hom ≫ (Rπ).map a.hom at hn
  have hp := compactPullback_comp_properIso_hom ℓ f K
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hp
  have hP : proEtalePullback ℓ f K = (compactPullback ℓ f).app K :=
    (compactPullback_app ℓ f K).symm
  simp only [compactWeilFrobenius, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  change (proEtalePullback ℓ f K).hom ≫ ((R!).map a).hom ≫ ((cπ).hom.app K).hom = _
  erw [hn, hP, reassoc_of% hp]

set_option quotPrecheck false in
local notation "β" => fun j f hf ↦
  fibreFrobeniusPullbackIso j f hf ≪≫
    CondensedRing.upperStarIsoLowerStarInv Λ (fibreGaloisFrobenius k X₀ j)

omit [Fact (ringChar k ≠ ℓ)] [Fact (ringChar kbar).Prime] [Fact (ringChar kbar ≠ ℓ)]
  [IsProper (Xbar).base.hom] in
private theorem fibreSections_frobenius (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base)
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    moduleSectionsToUpperStar Λ f.left ≫
        Functor.whiskerRight (β j f hf).hom (moduleSections Λ (Xbar).base.left) =
      (moduleSectionsLowerStarIso Λ (fibreGaloisFrobenius k X₀ j).inv).inv :=
  moduleSectionsToUpperStar_frobenius Λ (FiniteField.ringChar_prime k)
    (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k * j)
    (fibreGaloisFrobenius k X₀ j) hf

omit [IsProper (Xbar).base.hom] in
private theorem singlePullbackIso_hom_hom (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (f : (Xbar).base ⟶ (Xbar).base) :
    (singlePullbackIso (condensedCarrier F) hF f).hom.hom =
      (condensedPullbackSingleIso ℓ f.left (condensedCarrier F)).hom := by
  change 𝟙 _ ≫ (condensedPullbackSingleIso ℓ f.left (condensedCarrier F)).hom = _
  exact Category.id_comp _

set_option quotPrecheck false in
local notation "S₀" => DerivedCategory.singleFunctor
  (Mod (Sheaf (Scheme.ProEt.topology (Xbar).base.left) Ab)
    (rationalRing ℓ (Xbar).base.left)) 0

omit [Finite k] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar kbar).Prime]
  [Fact (ringChar kbar ≠ ℓ)] [IsProper (Xbar).base.hom] in
private theorem singleIso_hom_hom
    {M N : Mod (Sheaf (Scheme.ProEt.topology (Xbar).base.left) Ab.{u + 1})
      (rationalRing ℓ (Xbar).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) N) (e : M ≅ N) :
    (singleIso hM hN e).hom.hom = (S₀).map e.hom :=
  rfl

set_option quotPrecheck false in
local notation "coefficientFrobeniusIso" => fun F j f hf ↦
  (fibreFrobeniusPullbackIso j f hf).app (condensedCarrier F) ≪≫ condensedFrobeniusPowIso F j

omit [IsProper (Xbar).base.hom] in
private theorem derivedFrobeniusIso_comp (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base)
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (derivedFrobeniusIso F hF j f hf).hom.hom =
      (singlePullbackIso (condensedCarrier F) hF f).hom.hom ≫
        (singleIso (IsConstructibleModuleObject.upperStar _ f.left hF) hF
          (coefficientFrobeniusIso F j f hf)).hom.hom :=
  rfl

local notation "V" => derivedLinearSectionsAtPoint ℓ kbar
set_option quotPrecheck false in
local notation "T" => adicSectionsSingleIsoPoint ℓ kbar π

private def ordinaryWeilFrobenius (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base)
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (Rπ).obj (derivedCarrier F hF).obj ⟶ (Rπ).obj (derivedCarrier F hF).obj := by
  let K := derivedCarrier F hF
  let a := (derivedFrobeniusIso F hF j f hf).hom
  exact (derivedPointPullback ℓ f.left π π (congrArg CommaMorphism.left (comp_toPoint f))).app
    K.obj ≫ (Rπ).map a.hom

omit [IsProper (Xbar).base.hom] in
private theorem adicSectionsSingleIsoPoint_frobenius (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base)
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (T).hom.app F.obj.carrier ≫ (V).map (ordinaryWeilFrobenius F hF j f hf) =
    (adicWeilSectionsFrobenius F j).hom ≫ (T).hom.app F.obj.carrier := by
  have hr := fibreSections_frobenius (ℓ := ℓ) j f hf
  have h := adicSectionsSingleIsoPoint_pullback_of_iso ℓ kbar f.left π π
    (congrArg CommaMorphism.left (comp_toPoint f)) (fibreGaloisFrobenius k X₀ j)
    (fibreFrobeniusPullbackIso j f hf)
    (CondensedRing.upperStarIsoLowerStarInv Λ (fibreGaloisFrobenius k X₀ j))
    (fun M ↦ NatTrans.congr_app hr M)
    F.obj.carrier F.obj.carrier (F.frobeniusPowIso j) (coefficientFrobeniusIso F j f hf) rfl
  dsimp only [ordinaryWeilFrobenius]
  erw [derivedFrobeniusIso_comp F hF j f hf, singlePullbackIso_hom_hom F hF f, singleIso_hom_hom]
  simpa only [adicWeilSectionsFrobenius, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using! h

/-- The proper cohomology comparison intertwines the compact Frobenius operator with
the operator on cohomology of derived adic sections. -/
theorem compactCohomologyIsoAdic_frobenius (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (Xbar).base.left) (condensedCarrier F))
    (i : ℤ) (j : ℕ) (f : (Xbar).base ⟶ (Xbar).base) [IsProper f.left]
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    (pointGrade ℓ kbar i).map (compactWeilFrobenius F hF j f hf) ≫
        (compactCohomologyIsoAdic F hF i).hom =
      (compactCohomologyIsoAdic F hF i).hom ≫
        (DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
          WeilCoefficients.toModuleCat ℓ).map (adicWeilSectionsFrobenius F j).hom := by
  let K := derivedCarrier F hF
  let m := compactWeilFrobenius F hF j f hf
  let t := ordinaryWeilFrobenius F hF j f hf
  let G := gradedHom ℓ kbar (-i)
  let H := DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
    WeilCoefficients.toModuleCat ℓ
  let C := (compactCohomologyIsoOrdinaryPointGrade ℓ Xbar i).app K
  let U := (gradedHomIsoLinearSections ℓ kbar i).app ((Rπ).obj K.obj)
  let B := (T).app F.obj.carrier
  have hC : (pointGrade ℓ kbar i).map m ≫ C.hom = C.hom ≫ G.map t := by
    have hc := compactCohomologyIsoOrdinaryPointGrade_hom ℓ Xbar i K
    change C.hom = _ at hc
    change G.map m.hom ≫ C.hom = _
    rw [hc, ← G.map_comp, ← G.map_comp]
    apply congrArg G.map
    exact compactWeilFrobenius_ambient F hF j f hf
  have hU : G.map t ≫ U.hom = U.hom ≫ H.map ((V).map t) :=
    (gradedHomIsoLinearSections ℓ kbar i).hom.naturality t
  have hB : (V).map t ≫ B.inv = B.inv ≫ (adicWeilSectionsFrobenius F j).hom := by
    have h := adicSectionsSingleIsoPoint_frobenius F hF j f hf
    change B.hom ≫ (V).map t = (adicWeilSectionsFrobenius F j).hom ≫ B.hom at h
    refine (B.eq_comp_inv.mpr ?_).symm
    calc
      (B.inv ≫ (adicWeilSectionsFrobenius F j).hom) ≫ B.hom =
          B.inv ≫ (adicWeilSectionsFrobenius F j).hom ≫ B.hom := Category.assoc _ _ _
      _ = B.inv ≫ B.hom ≫ (V).map t := congrArg (B.inv ≫ ·) h.symm
      _ = (V).map t := B.inv_hom_id_assoc _
  have hBH : H.map ((V).map t) ≫ H.map B.inv =
      H.map B.inv ≫ H.map (adicWeilSectionsFrobenius F j).hom := by
    rw [← H.map_comp, ← H.map_comp, hB]
  simp only [compactCohomologyIsoAdic, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  change (pointGrade ℓ kbar i).map m ≫ C.hom ≫ U.hom ≫ H.map B.inv =
    C.hom ≫ U.hom ≫ H.map B.inv ≫ H.map (adicWeilSectionsFrobenius F j).hom
  rw [reassoc_of% hC, reassoc_of% hU, hBH]

section Comparison

variable {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {P : CoefficientPresentation ℓ 𝒪 K}

/-- The realization comparison carries the operator of a reduction system to proper pullback
followed by the derived Weil structure. -/
theorem WeilSheafData.cohomologyOperator_eq_compactWeilFrobenius
    {D : ComparisonData.{u, wX, wY, wR} P («Ω» := AlgebraicClosure k)}
    {L : LisseSystems 𝒪 X₀} (W : WeilSheafData (P := P) X₀ D L)
    [HasDerivedCategory.{wX} (ModuleSheaf (geometricFibre k X₀).base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)]
    (i j : ℕ) (hj : 0 < j)
    (f : (Xbar).base ⟶ (Xbar).base) [IsProper f.left]
    (h : f.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (hf : f.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    let R := ComparisonData.realization (P := P) D
    let S := fibreSystem (P := P) X₀ R L
    let a := fibreFrobeniusCoefficient (P := P) X₀ R L j f h
    let e := (ComparisonData.cohomologyIso (P := P) D Xbar i).app S
    let s := WeilSheafData.iso (P := P) W
    (proEtaleCohomology ℓ Xbar i).map s.inv ≫ e.inv ≫
        (extendedLambdaModules P).map (frobeniusOperator (S := S.obj) i a.hom) ≫ e.hom ≫
        (proEtaleCohomology ℓ Xbar i).map s.hom =
      (pointGrade ℓ kbar i).map (compactWeilFrobenius
        (WeilSheafData.weilSheaf (P := P) W) (WeilSheafData.constructible (P := P) W) j f hf) := by
  intro R S a e s
  let G := pointGrade ℓ kbar i
  have hD : (extendedLambdaModules P).map (frobeniusOperator (S := S.obj) i a.hom) ≫ e.hom =
    e.hom ≫ G.map (proEtalePullback ℓ f ((R.realize Xbar).obj S) ≫
      (R!).map (R.pullbackCoefficient f a)) :=
    ComparisonData.cohomologyEndomorphism (P := P) D Xbar f i S S a
  have hP : (R!).map s.inv ≫ proEtalePullback ℓ f ((R.realize Xbar).obj S) =
      proEtalePullback ℓ f (derivedCarrier (WeilSheafData.weilSheaf (P := P) W)
        (WeilSheafData.constructible (P := P) W)) ≫ (R!).map ((ordinaryPullback ℓ f).map s.inv) := by
    simpa only [compactPullback_app, proEtalePullback] using!
      compactPullback_naturality ℓ f s.inv
  change G.map ((R!).map s.inv) ≫ e.inv ≫
    (extendedLambdaModules P).map (frobeniusOperator (S := S.obj) i a.hom) ≫ e.hom ≫
    G.map ((R!).map s.hom) = _
  rw [← Category.assoc _ e.hom, hD]
  simp only [Iso.inv_hom_id_assoc, ← G.map_comp, Category.assoc]
  congr 1
  rw [← Category.assoc ((R!).map s.inv), hP,
    WeilSheafData.frobenius (P := P) W j hj f h hf]
  have hs : (ordinaryPullback ℓ f).map s.inv ≫ (ordinaryPullback ℓ f).map s.hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id]
    exact (ordinaryPullback ℓ f).map_id _
  dsimp only [s] at hs ⊢
  simp only [compactWeilFrobenius, Category.assoc, ← (R!).map_comp, reassoc_of% hs,
    Iso.inv_hom_id, Category.comp_id]

end Comparison

private theorem linearEquiv_intertwine {R M N U : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid U] [Module R U]
    (c : M ≃ₗ[R] N) (a : U ≃ₗ[R] N)
    (m : M →ₗ[R] M) (b : N →ₗ[R] N) (n : U →ₗ[R] U)
    (hc : ∀ x, c (m x) = b (c x)) (ha : ∀ x, a (n x) = b (a x)) :
    (c.trans a.symm).toLinearMap ∘ₗ m = n ∘ₗ (c.trans a.symm).toLinearMap := by
  apply LinearMap.ext
  intro x
  change a.symm (c (m x)) = n (a.symm (c x))
  apply a.injective
  rw [a.apply_symm_apply, hc, ha, a.apply_symm_apply]

set_option maxHeartbeats 1600000 in
/-- The extended Frobenius operator of a lisse reduction system becomes the corresponding
Frobenius power on the cohomology of its Weil sheaf on the proper geometric fibre. -/
theorem cohomologyFrobenius : CohomologyFrobeniusStatement.{u, wX, wY, wR} := by
  intro k hk hfinite X₀ hover hfiniteType hcompact hseparated ℓ hprime hchar hprimeBar hcharBar
    𝒪 K hring hlocal hfield halgebra P D L W hproper hderivedX hderivedR i j hj f hf
  have : IsProper (f.left ≫ (geometricFibre k X₀).base.hom) := by
    rw [Over.w f]
    exact hproper
  have : IsProper f.left := IsProper.of_comp f.left (geometricFibre k X₀).base.hom
  have hFr := fibreFrobeniusLift_left_eq X₀ j f hf
  let F := WeilSheafData.weilSheaf (P := P) W
  let hF := WeilSheafData.constructible (P := P) W
  let C := compactCohomologyIsoAdic F hF i
  let A := weilCohomologyAdicEquiv F (i : ℤ)
  let e := C.toLinearEquiv.trans A.symm
  let m := (pointGrade ℓ (AlgebraicClosure k) (i : ℤ)).map (compactWeilFrobenius F hF j f hFr)
  let b := (DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
    WeilCoefficients.toModuleCat ℓ).map (adicWeilSectionsFrobenius F j).hom
  have hC : m ≫ C.hom = C.hom ≫ b := compactCohomologyIsoAdic_frobenius F hF i j f hFr
  have hx (x : _) : C.hom (m x) = b (C.hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hC) x
  have he : e.toLinearMap ∘ₗ m.hom =
      ((F.cohomology (i : ℤ)).frobeniusEnd ^ j) ∘ₗ e.toLinearMap :=
    linearEquiv_intertwine C.toLinearEquiv A m.hom b.hom _ hx
      (weilCohomologyAdicEquiv_frobenius F (i : ℤ) j)
  refine ⟨e, ?_⟩
  have hW := WeilSheafData.cohomologyOperator_eq_compactWeilFrobenius
    (P := P) W i j hj f hf hFr
  erw [hW]
  exact he

end Langlands.Geometry.LambdaAdicWeilSheaf
