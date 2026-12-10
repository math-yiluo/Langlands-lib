import Langlands.Geometry.LambdaAdicWeilCohomologyTransport
import WeilConjectures.TraceFormula.PointFiberFunctor
import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleHom
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalars

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing

universe u

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

section Point

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSepClosed k]

local notation "A" => PointMod ℓ k
local notation "S" => DerivedCategory.singleFunctor A 0
local notation "P" => 𝟙_ A
local notation "D" => DerivedCategory A

private def pointSingleUnitIso : 𝟙_ D ≅ (S).obj P :=
  asIso (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := A))) ≪≫
    (DerivedCategory.quotientCompQhIso A).app (𝟙_ (CochainComplex A ℤ)) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ A 0).symm.app P

omit [IsSepClosed k] in
private theorem pointScalar_single (c : PadicAlgCl ℓ) :
    (pointScalar ℓ k c).asHom ≫ (pointSingleUnitIso ℓ k).hom =
      (pointSingleUnitIso ℓ k).hom ≫ (S).map (pointUnitEndRingHom ℓ k c).asHom := by
  let F := HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⋙
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let θ := (DerivedCategory.singleFunctorIsoCompQ A 0) ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso A).symm
  let p := pointUnitEndRingHom ℓ k c
  let e₀ := asIso (Functor.LaxMonoidal.ε (DerivedCategory.Qh (C := A)))
  have hp : (pointScalar ℓ k c).asHom = e₀.hom ≫ F.map p.asHom ≫ e₀.inv := by
    let C := boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (point k).left)
    let e := RingEquiv.ofBijective (C.ι.mapEndRingHom (𝟙_ C.FullSubcategory))
      ((ObjectProperty.fullyFaithfulι _).mulEquivEnd _).bijective
    let q := e₀.symm.conjRingEquiv (F.mapEndRingHom P p)
    exact congrArg (fun z ↦ z.asHom) (e.apply_symm_apply q)
  rw [hp]
  change (e₀.hom ≫ F.map p.asHom ≫ e₀.inv) ≫ e₀.hom ≫ θ.inv.app P =
    (e₀.hom ≫ θ.inv.app P) ≫ (S).map p.asHom
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (e₀.hom ≫ ·) (θ.inv.naturality p.asHom)

omit [Fact (ringChar k).Prime] in
private def pointShiftAdj (i : ℤ) : shiftFunctor D (-i) ⊣ shiftFunctor D i :=
  (shiftEquiv' D (-i) i (neg_add_cancel i)).toAdjunction

omit [Fact (ringChar k).Prime] in
private def pointDegreeHomEquiv (i : ℤ) (Y : D) :
    (shiftedUnit ℓ k (-i) ⟶ Y) ≃ (P ⟶ (DerivedCategory.homologyFunctor A i).obj Y) :=
  let adj := pointShiftAdj ℓ k i
  let Z := (shiftFunctor D i).obj Y
  let h := (DerivedCategory.homologyFunctor A 0).shiftIso i 0 i (add_zero i)
  (adj.homEquiv _ _).trans (((pointSingleUnitIso ℓ k).homCongr (Iso.refl Z)).trans
    ((DerivedCategory.singleFunctorZeroHomEquiv P Z).trans
      ((Iso.refl P).homCongr (h.app Y))))

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
private theorem pointDegreeHomEquiv_apply (i : ℤ) (Y : D) (x : shiftedUnit ℓ k (-i) ⟶ Y) :
    pointDegreeHomEquiv ℓ k i Y x =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).inv.app P ≫
        (DerivedCategory.homologyFunctor A 0).map
          ((pointSingleUnitIso ℓ k).inv ≫ ((pointShiftAdj ℓ k i).homEquiv _ _) x) ≫
        ((DerivedCategory.homologyFunctor A 0).shiftIso i 0 i (add_zero i)).hom.app Y := by
  simp only [pointDegreeHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id, DerivedCategory.singleFunctorZeroHomEquiv_apply,
    Iso.app_hom, Category.assoc]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
private theorem pointDegreeHomEquiv_add (i : ℤ) (Y : D) (x y : shiftedUnit ℓ k (-i) ⟶ Y) :
    pointDegreeHomEquiv ℓ k i Y (x + y) =
      pointDegreeHomEquiv ℓ k i Y x + pointDegreeHomEquiv ℓ k i Y y := by
  let adj := pointShiftAdj ℓ k i
  have ha : (adj.homEquiv (𝟙_ D) Y) (x + y) =
      (adj.homEquiv (𝟙_ D) Y) x + (adj.homEquiv (𝟙_ D) Y) y :=
    (adj.homAddEquiv (𝟙_ D) Y).map_add x y
  simp only [pointDegreeHomEquiv_apply]
  rw [ha]
  simp only [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp]
  rfl

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
private theorem pointDegreeHomEquiv_comp (i : ℤ) {Y Z : D}
    (x : shiftedUnit ℓ k (-i) ⟶ Y) (f : Y ⟶ Z) :
    pointDegreeHomEquiv ℓ k i Z (x ≫ f) = pointDegreeHomEquiv ℓ k i Y x ≫
      (DerivedCategory.homologyFunctor A i).map f := by
  simp only [pointDegreeHomEquiv_apply, Adjunction.homEquiv_naturality_right, Functor.map_comp,
    Category.assoc]
  let H := DerivedCategory.homologyFunctor A 0
  let e := H.shiftIso i 0 i (add_zero i)
  have h : H.map ((shiftFunctor D i).map f) ≫ e.hom.app Z =
      e.hom.app Y ≫ (DerivedCategory.homologyFunctor A i).map f := e.hom.naturality f
  erw [h]

private theorem pointDegreeHomEquiv_smul (i : ℤ) (Y : D)
    (c : PadicAlgCl ℓ) (x : shiftedUnit ℓ k (-i) ⟶ Y) :
    pointDegreeHomEquiv ℓ k i Y
        ((shiftFunctor D (-i)).map (pointScalar ℓ k c).asHom ≫ x) =
      (pointUnitEndRingHom ℓ k c).asHom ≫ pointDegreeHomEquiv ℓ k i Y x := by
  have hs := pointScalar_single ℓ k c
  have h' : (pointSingleUnitIso ℓ k).inv ≫ (pointScalar ℓ k c).asHom =
      (S).map (pointUnitEndRingHom ℓ k c).asHom ≫ (pointSingleUnitIso ℓ k).inv := by
    calc
      _ = (pointSingleUnitIso ℓ k).inv ≫ (pointScalar ℓ k c).asHom ≫
          (pointSingleUnitIso ℓ k).hom ≫ (pointSingleUnitIso ℓ k).inv := by
            rw [Iso.hom_inv_id, Category.comp_id]
      _ = _ := by rw [reassoc_of% hs, Iso.inv_hom_id_assoc]
  let adj := pointShiftAdj ℓ k i
  have ha :
      (adj.homEquiv (𝟙_ D) Y) ((shiftFunctor D (-i)).map (pointScalar ℓ k c).asHom ≫ x) =
        (pointScalar ℓ k c).asHom ≫ (adj.homEquiv (𝟙_ D) Y) x :=
    adj.homEquiv_naturality_left (pointScalar ℓ k c).asHom x
  let H := DerivedCategory.homologyFunctor A 0
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
  have hn : (pointUnitEndRingHom ℓ k c).asHom ≫ e.inv.app P =
      e.inv.app P ≫ H.map ((S).map (pointUnitEndRingHom ℓ k c).asHom) :=
    e.inv.naturality _
  simp only [pointDegreeHomEquiv_apply]
  rw [ha, reassoc_of% h']
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]

/-- In cohomological degree `i`, the graded morphisms out of the shifted derived unit identify
with sections of the `i`-th cohomology module on the point. -/
def gradedHomIsoPointSections (i : ℤ) :
    gradedHom ℓ k (-i) ≅
      DerivedCategory.homologyFunctor A i ⋙ pointSections ℓ k ⋙ WeilCoefficients.toModuleCat ℓ :=
  NatIso.ofComponents (fun Y ↦
    ({ toEquiv := pointDegreeHomEquiv ℓ k i Y
       map_add' := pointDegreeHomEquiv_add ℓ k i Y
       map_smul' := fun c x ↦ pointDegreeHomEquiv_smul ℓ k i Y c x } :
      (gradedHom ℓ k (-i)).obj Y ≃ₗ[PadicAlgCl ℓ]
        ((DerivedCategory.homologyFunctor A i ⋙ pointSections ℓ k ⋙
          WeilCoefficients.toModuleCat ℓ).obj Y)).toModuleIso)
    (fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ pointDegreeHomEquiv_comp ℓ k i x f))

local notation "s" => (Spec (CommRingCat.of k))
local notation "T" => Scheme.ProEt.mk (𝟙 s)
local notation "R" => condensedRingObj (Profinite.padicAlgClRingObj ℓ) s
local notation "E" => Equivalence.functor (adicSheafEquivCondensedMod ℓ s)

private def pointSectionsEvalEquiv (M : AdicSheaf ℓ s) :
    (pointSections ℓ k).obj ((E).obj M) ≃ₗ[ULift.{u + 1} (PadicAlgCl ℓ)]
      M.X.obj.obj (op (T)) :=
  AddEquiv.toLinearEquiv
    ((Mod.regularHomAddEquiv ((E).obj M)).trans
      (Sheaf.unitHomEvalAddEquiv (Scheme.ProEt.isTerminalMkId s) ((E).obj M).X)) fun c x ↦ by
    let N := (E).obj M
    let σ := (constRingHom (Profinite.padicAlgClRingObj ℓ)
      (Profinite.PadicAlgCl.constRingHom ℓ) s c.down).hom
    let x' : Mod.regular R ⟶ N := x
    change Sheaf.unitHomEval (T) (η[R] ≫ (Mod.regularLift (Mod.regular R) σ ≫ x').hom) =
      c • @id (M.X.obj.obj (op (T))) (Sheaf.unitHomEval (T) (η[R] ≫ x'.hom))
    exact (congrArg (Sheaf.unitHomEval (T)) (Mod.one_comp_regularLift_comp_hom σ x')).trans
      (unitHomEval_comp_globalSmul_constRingHom ℓ s M (η[R] ≫ x'.hom) c.down)

/-- On the separably closed point, sections of the condensed module are adic sections with
the same scalar action. -/
def adicEquivCompPointSectionsIso :
    (E) ⋙ pointSections ℓ k ≅ adicGlobalSections ℓ s :=
  (NatIso.ofComponents (G := AdicSheaf.forget s ⋙
      (sheafSections (Scheme.ProEt.topology s) (WeilCoefficients.{u} ℓ)).obj (op (T)))
    (fun M ↦ (pointSectionsEvalEquiv ℓ k M).toModuleIso)
    (fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      let x' : Mod.regular R ⟶ (E).obj _ := x
      let g := (E).map f
      exact (congrArg (Sheaf.unitHomEval (T)) (Category.assoc η[R] x'.hom g.hom).symm).trans
        (Sheaf.unitHomEval_comp (T) (η[R] ≫ x'.hom) g.hom)))) ≪≫
    Functor.isoWhiskerLeft (AdicSheaf.forget s)
      (Sheaf.ΓNatIsoSheafSections _ _ (Scheme.ProEt.isTerminalMkId s)).symm

end Point

end Langlands.Geometry.LambdaAdicWeilSheaf
