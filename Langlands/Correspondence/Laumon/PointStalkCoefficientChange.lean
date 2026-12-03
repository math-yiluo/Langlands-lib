import Langlands.Correspondence.Laumon.PointStalkHom
import Langlands.Correspondence.Laumon.RegularExtendScalarsSmul
import Langlands.CategoryTheory.TransportCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullFac
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullCube
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsRegularEnd
import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsTriangulated

/-!
# Change of coefficients on stalk cohomology

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed coefficient rings, `T` the derived
extension of scalars along `a`, and `c : T C₀ ⟶ C` a morphism from the extension of scalars of a
`Λ`-complex `C₀` on the special fibre of a strict chart to a `Λ'`-complex `C`. Through the
description of stalk cohomology by morphisms on the point (`pointSectionsHomEquiv`), `T` induces
an additive map `Hⁿ(C₀)_x ⟶ Hⁿ(C)_x`, `v ↦ ε ≫ T(v) ≫ d ≫ Lx^*(c)`. It carries the stalk action
of maps `act₀` on `C₀` to that of maps `act` on `C` whenever `c` is compatible with them.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

/-- The derived extension of scalars along a coefficient change is additive, being a left
adjoint (`Mod.derivedExtendMapDerivedCategoryAdjunction`, for the symmetric structure
`proEtSheafSymmetricCategory Y`). -/
instance additive_leftDerivedExtendScalars_coefficientMap (Y : Scheme.{u}) :
    (L(Mod.extendScalars (coefficientMap a Y))).Additive := by
  let := proEtSheafSymmetricCategory Y
  exact (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a Y)).left_adjoint_additive

/-- The coherence of `derivedUpperStarExtendScalarsIso a` with the composition isomorphisms
`leftDerivedUpperStarCompOfEq` of a factorization `p ≫ q = pq`. -/
theorem derivedUpperStarExtendScalarsIso_compOfEq {X Y Z : Scheme.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    {pq : X ⟶ Z} (h : p ≫ q = pq)
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) :
    (derivedUpperStarExtendScalarsIso a pq).hom.app M ≫
        (leftDerivedUpperStarCompOfEq Λ' h).hom.app
          ((Mod.extendScalars (coefficientMap a Z)).leftDerivedFunctor.obj M) =
      (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctor.map
          ((leftDerivedUpperStarCompOfEq Λ h).hom.app M) ≫
        (derivedUpperStarExtendScalarsIso a p).hom.app (L((q)^*⟦Λ⟧).obj M) ≫
        L((p)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso a q).hom.app M) := by
  subst h
  exact derivedUpperStarExtendScalarsIsoCompCoherence a p q M

variable {F : Type u} [CommRing F]

/-- The identification `Λ'[-n] ≅ T(Λ[-n])` on `Spec ℤ`. -/
def specZUnitShiftExtendScalars (n : ℤ) :
    specZUnitShift Λ' n ⟶
      (Mod.extendScalars (coefficientMap a specZ)).leftDerivedFunctor.obj (specZUnitShift Λ n) :=
  (shiftFunctor _ (-n)).map (leftDerivedExtendScalarsSingleRegularIso a specZ).inv ≫
    ((Mod.extendScalars (coefficientMap a specZ)).leftDerivedFunctor.commShiftIso (-n)).inv.app _

/-- The comparison `Lπ^*(Λ'[-n]) ⟶ T(Lπ^*(Λ[-n]))` on the point. -/
def pointUnitShiftExtendScalars (n : ℤ) :
    L((toSpecZ (Spec (.of F)))^*⟦Λ'⟧).obj (specZUnitShift Λ' n) ⟶
      (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor.obj
        (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n)) :=
  L((toSpecZ (Spec (.of F)))^*⟦Λ'⟧).map (specZUnitShiftExtendScalars a n) ≫
    (derivedUpperStarExtendScalarsIso a (toSpecZ (Spec (.of F)))).inv.app _

instance isIso_specZUnitShiftExtendScalars (n : ℤ) : IsIso (specZUnitShiftExtendScalars a n) := by
  unfold specZUnitShiftExtendScalars
  infer_instance

instance isIso_pointUnitShiftExtendScalars (n : ℤ) :
    IsIso (pointUnitShiftExtendScalars (F := F) a n) := by
  unfold pointUnitShiftExtendScalars
  infer_instance

/-- The identification `Λ'[-n] ≅ T(Λ[-n])` is compatible with the constant scalars `s ∈ Γ Λ`
and `Γ(a)(s) ∈ Γ Λ'`. -/
theorem specZUnitShiftExtendScalars_comp_map (n : ℤ) (s : MonObj.Γ Λ) :
    specZUnitShiftExtendScalars a n ≫
        (Mod.extendScalars (coefficientMap a specZ)).leftDerivedFunctor.map
          ((shiftFunctor _ (-n)).map
            ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ s).unop.asHom)) =
      (shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ' (MonObj.Γ.map a s)).unop.asHom) ≫
        specZUnitShiftExtendScalars a n :=
  Langlands.CategoryTheory.shift_inv_comp_commShift_comp_map
    (Mod.extendScalars (coefficientMap a specZ)).leftDerivedFunctor (-n)
    (leftDerivedExtendScalarsSingleRegularIso a specZ) _ _
    (leftDerivedExtendScalarsSingleRegularIso_inv_comp_map a specZ s)

/-- The comparison `Lπ^*(Λ'[-n]) ⟶ T(Lπ^*(Λ[-n]))` is compatible with the constant scalars. -/
theorem pointUnitShiftExtendScalars_comp_map (n : ℤ) (s : MonObj.Γ Λ) :
    pointUnitShiftExtendScalars (F := F) a n ≫
        (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor.map
          (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
            ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ s).unop.asHom))) =
      L((toSpecZ (Spec (.of F)))^*⟦Λ'⟧).map ((shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ' (MonObj.Γ.map a s)).unop.asHom)) ≫
        pointUnitShiftExtendScalars a n :=
  Langlands.CategoryTheory.unit_comp_map_map_eq
    (derivedUpperStarExtendScalarsIso a (toSpecZ (Spec (.of F))))
    (specZUnitShiftExtendScalars a n) _ _ (specZUnitShiftExtendScalars_comp_map a n s)

section Chart

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The change of coefficients on morphisms from the unit on the point:
`v ↦ ε ≫ T(v) ≫ d_x ≫ Lx^*(c)` for `c : T C₀ ⟶ C`. -/
def coefficientChangeHom (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ L((x)^*⟦Λ⟧).obj C₀) →+
      (L((toSpecZ (Spec (.of F)))^*⟦Λ'⟧).obj (specZUnitShift Λ' n) ⟶ L((x)^*⟦Λ'⟧).obj C) where
  toFun v := pointUnitShiftExtendScalars a n ≫
    (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor.map v ≫
      (derivedUpperStarExtendScalarsIso a x).hom.app C₀ ≫ L((x)^*⟦Λ'⟧).map c
  map_zero' := by
    simp
  map_add' v w := by
    simp [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- **Equivariance of the change of coefficients.** If `c : T C₀ ⟶ C` carries the maps `act₀` to
the maps `act` (`T(act₀) ≫ c = d_s ≫ Ls^*(c) ≫ act`), the change of coefficients carries the
action `v ↦ c ≫ Lτ^*(v) ≫ t` of `pointStalkSemilinearTransport` on `C₀` to the one on `C`. -/
theorem coefficientChangeHom_transport (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C)
    (act₀ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C₀ ⟶ C₀)
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).obj C ⟶ C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hact : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.map
        (act₀ σ hσ) ≫ c =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app C₀ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map c ≫ act σ hσ)
    (v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ L((x)^*⟦Λ⟧).obj C₀) :
    coefficientChangeHom a f n c x
        ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
            (specZUnitShift Λ n) ≫
          L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map v ≫
          pointStalkSemilinearTransport Λ C₀ act₀ x σ hσ τ hx) =
      (leftDerivedUpperStarCompOfEq Λ' (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (specZUnitShift Λ' n) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ'⟧).map (coefficientChangeHom a f n c x v) ≫
        pointStalkSemilinearTransport Λ' C act x σ hσ τ hx := by
  refine Langlands.CategoryTheory.transport_comp_map_comp
    (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor
    (derivedUpperStarExtendScalarsIso a (Spec.map (CommRingCat.ofHom τ)))
    (pointUnitShiftExtendScalars a n)
    ((derivedUpperStarExtendScalarsIso a x).hom.app C₀ ≫ L((x)^*⟦Λ'⟧).map c) _ _ _ _ v ?_ ?_
  · exact Langlands.CategoryTheory.unit_comp_map_comp
      (Mod.extendScalars (coefficientMap a specZ)).leftDerivedFunctor
      (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor
      (derivedUpperStarExtendScalarsIso a (toSpecZ (Spec (.of F))))
      (derivedUpperStarExtendScalarsIso a (Spec.map (CommRingCat.ofHom τ)))
      (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
      (leftDerivedUpperStarCompOfEq Λ' (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom
      (fun M ↦ derivedUpperStarExtendScalarsIso_compOfEq a _ M) (specZUnitShiftExtendScalars a n)
  · exact Langlands.CategoryTheory.transport_map_comp_eq
      (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor
      (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor
      (leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom τ)) x)
      (leftDerivedUpperStarComp Λ x (strictChartSpecialGalois f σ hσ))
      (leftDerivedUpperStarComp Λ' (Spec.map (CommRingCat.ofHom τ)) x)
      (leftDerivedUpperStarComp Λ' x (strictChartSpecialGalois f σ hσ))
      (derivedUpperStarExtendScalarsIso a x)
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ))
      (derivedUpperStarExtendScalarsIso a (Spec.map (CommRingCat.ofHom τ)))
      (derivedUpperStarExtendScalarsIso a (Spec.map (CommRingCat.ofHom τ) ≫ x))
      (derivedUpperStarExtendScalarsIso a (x ≫ strictChartSpecialGalois f σ hσ))
      (fun M ↦ derivedUpperStarExtendScalarsIsoCompCoherence a _ _ M)
      (fun M ↦ derivedUpperStarExtendScalarsIsoCompCoherence a _ _ M)
      c (act₀ σ hσ) (act σ hσ) hact _ _ _
      (derivedUpperStarExtendScalarsIso_hom_app_eqToHom a hx.symm C₀)
      (eqToHom_naturality (fun y : Spec (.of F) ⟶ strictChartSpecial ι f ↦ L((y)^*⟦Λ'⟧).map c)
        hx.symm)

/-- The change of coefficients on the cohomology of the stalk coefficient complexes, through
`pointSectionsHomEquiv`. -/
def coefficientChangeStalk (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    pointStalkCohomology Λ f C₀ x n →+ pointStalkCohomology Λ' f C x n :=
  ((pointSectionsHomEquiv Λ' n (L((x)^*⟦Λ'⟧).obj C)).symm.toAddMonoidHom.comp
    (coefficientChangeHom a f n c x)).comp
      (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C₀)).toAddMonoidHom

theorem pointSectionsHomEquiv_coefficientChangeStalk (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (y : pointStalkCohomology Λ f C₀ x n) :
    pointSectionsHomEquiv Λ' n (L((x)^*⟦Λ'⟧).obj C) (coefficientChangeStalk a f n c x y) =
      coefficientChangeHom a f n c x (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C₀) y) :=
  (pointSectionsHomEquiv Λ' n (L((x)^*⟦Λ'⟧).obj C)).apply_symm_apply _

/-- **Equivariance on stalk cohomology.** If `c : T C₀ ⟶ C` carries the maps `act₀` to the maps
`act`, the change of coefficients on stalk cohomology carries the action `pointStalkAction` of
`act₀` to that of `act`. -/
theorem coefficientChangeStalk_pointStalkAction (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C)
    (act₀ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C₀ ⟶ C₀)
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).obj C ⟶ C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
    (hact : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.map
        (act₀ σ hσ) ≫ c =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app C₀ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map c ≫ act σ hσ)
    (y : pointStalkCohomology Λ f C₀ x n) :
    coefficientChangeStalk a f n c x
        (((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ f C₀ act₀ x σ hσ τ hx)).hom y) =
      ((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ' f C act x σ hσ τ hx)).hom (coefficientChangeStalk a f n c x y) := by
  refine (pointSectionsHomEquiv Λ' n (L((x)^*⟦Λ'⟧).obj C)).injective ?_
  refine (pointSectionsHomEquiv_coefficientChangeStalk a f n c x _).trans ?_
  refine (congrArg (coefficientChangeHom a f n c x)
    (pointSectionsHomEquiv_pointStalkAction Λ f C₀ act₀ x σ hσ τ hx n y)).trans ?_
  refine (coefficientChangeHom_transport a f n c act₀ act x σ hσ τ hx hact _).trans ?_
  refine Eq.trans ?_ (pointSectionsHomEquiv_pointStalkAction Λ' f C act x σ hσ τ hx n _).symm
  exact congrArg (fun z ↦ (leftDerivedUpperStarCompOfEq Λ'
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app (specZUnitShift Λ' n) ≫
      L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ'⟧).map z ≫ pointStalkSemilinearTransport Λ' C act x σ hσ τ hx)
    (pointSectionsHomEquiv_coefficientChangeStalk a f n c x y).symm

/-- **Semilinearity.** The change of coefficients on stalk cohomology is semilinear along
`Γ(a) : Γ Λ ⟶ Γ Λ'`. -/
theorem coefficientChangeStalk_smul (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C)
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (s : MonObj.Γ Λ)
    (y : pointStalkCohomology Λ f C₀ x n) :
    coefficientChangeStalk a f n c x (s • y) =
      MonObj.Γ.map a s • coefficientChangeStalk a f n c x y := by
  refine (pointSectionsHomEquiv Λ' n (L((x)^*⟦Λ'⟧).obj C)).injective ?_
  refine (pointSectionsHomEquiv_coefficientChangeStalk a f n c x _).trans ?_
  refine (congrArg (coefficientChangeHom a f n c x)
    (pointSectionsHomEquiv_smul Λ n (L((x)^*⟦Λ⟧).obj C₀) s y)).trans ?_
  refine (Langlands.CategoryTheory.comp_map_comp_comp_eq (pointUnitShiftExtendScalars a n) _ _ _
    ((derivedUpperStarExtendScalarsIso a x).hom.app C₀ ≫ L((x)^*⟦Λ'⟧).map c)
    (pointUnitShiftExtendScalars_comp_map a n s)).trans ?_
  refine Eq.trans ?_ (pointSectionsHomEquiv_smul Λ' n (L((x)^*⟦Λ'⟧).obj C) _ _).symm
  exact congrArg (_ ≫ ·) (pointSectionsHomEquiv_coefficientChangeStalk a f n c x y).symm

end Chart

end Langlands.Henniart.Laumon
