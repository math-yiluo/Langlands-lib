import Langlands.Algebra.AdicFiniteGeneration
import Langlands.CategoryTheory.RightDerivedCoyonedaHom
import Langlands.Correspondence.Laumon.RegularHomComap
import Langlands.Correspondence.Laumon.DerivedCompleteSectionsFiniteStatement
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [local instance] Langlands.Henniart.Laumon.isCommMonObj_condensedRingObj_symmetric

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Sections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (X : Scheme.{u})

/-- The `n`-th cohomology of the terminal sections `RΓ V` is the group of morphisms from the
regular module in degree zero to `V⟦n⟧`. -/
theorem nonempty_homology_coefficientSections_addEquiv
    (V : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.obj V) ≃+
      ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X)) ⟶ V⟦n⟧)) :=
  Langlands.CategoryTheory.nonempty_homology_rightDerivedFunctor_addEquiv
    (condensedRingCoefficientSections Λ X) (Mod.regular (condensedRingObj Λ X))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)) V n

/-- If the cohomology groups of `RΓ V` are finite, so are the groups of morphisms from the
regular module in degree zero into the shifts of `V`. -/
theorem finite_hom_singleRegular_shift
    (V : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (hV : ∀ k : ℤ, Finite ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) k).obj
        ((condensedRingCoefficientSections Λ X).rightDerivedFunctor.obj V)))
    (n : ℤ) :
    Finite ((DerivedCategory.singleFunctor _ 0).obj (Mod.regular (condensedRingObj Λ X)) ⟶ V⟦n⟧) :=
  have := hV n
  let ⟨e⟩ := nonempty_homology_coefficientSections_addEquiv Λ X V n
  Finite.of_equiv _ e.toEquiv

end Sections

section Triangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a distinguished triangle `A --k--> A --g--> B --> A⟦1⟧` whose first morphism is the
multiplication by an integer `k`, a morphism to `A` killed by `g` is a multiple of `k` (stated
for any integer `k'` equal to `k`). -/
theorem exists_eq_zsmul_of_comp_eq_zero {A B : C} (k : ℤ) (g : A ⟶ B) (δ : B ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (k • 𝟙 A) g δ ∈ distTriang C) {X : C} (x : X ⟶ A) (hx : x ≫ g = 0)
    (k' : ℤ) (hk : k = k') :
    ∃ z : X ⟶ A, x = k' • z := by
  subst hk
  obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₂ _ hT x hx
  exact ⟨z, hz.trans ((Preadditive.comp_zsmul _ _ _).trans
    (congrArg (k • ·) (Category.comp_id z)))⟩

end Triangulated

section Integral

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : PadicAlgCl.FiniteIntermediateField ℓ} {Z : Scheme.{u}}

/-- **Finite generation of the cohomology of a derived complete complex.** Let `Y` be a derived
complete complex of `𝒪_E`-module objects on `Z_proét` whose reductions modulo `ℓ^(m+1)` have
finite cohomology groups `Hᵏ(RΓ(Y ⊗ᴸ 𝒪_E/ℓ^(m+1)))`. Then every cohomology group of `RΓ Y` is a
finitely generated module over the global sections of `𝒪_E`. -/
theorem moduleFinite_homology_coefficientSections_of_derivedCompleteIntegers
    (Y : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Z)))
    (hY : derivedCompleteIntegers ℓ E.1 Z Y)
    (hfin : ∀ (m : ℕ) (k : ℤ), Finite ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (MonObj.Γ (Profinite.integersModPowRingObj ℓ E.1 (m + 1)))) k).obj
          ((condensedRingCoefficientSections (Profinite.integersModPowRingObj ℓ E.1 (m + 1))
            Z).rightDerivedFunctor.obj
            ((Mod.extendScalars (integersModPowReduction Z ℓ E.1 (m + 1))).leftDerivedFunctor.obj
              Y))))
    (n : ℤ) :
    Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicIntegersRingObj ℓ E.1))) n).obj
          ((condensedRingCoefficientSections (Profinite.padicIntegersRingObj ℓ E.1)
            Z).rightDerivedFunctor.obj Y)) := by
  have e0 := nonempty_homology_coefficientSections_addEquiv
    (Profinite.padicIntegersRingObj ℓ E.1) Z Y n
  obtain ⟨e⟩ := e0
  let U := (DerivedCategory.singleFunctor _ 0).obj
    (Mod.regular (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Z))
  let S := shiftEquiv' (DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Z))) (-n) n (neg_add_cancel n)
  have : S.functor.Additive := inferInstanceAs (shiftFunctor _ (-n)).Additive
  let e' := e.trans (S.toAdjunction.homAddEquiv U Y).symm
  have hW : ∀ (m : ℕ) (j : ℤ), Finite ((DerivedCategory.singleFunctor _ 0).obj
      (Mod.regular (condensedRingObj (Profinite.integersModPowRingObj ℓ E.1 (m + 1)) Z)) ⟶
        (shiftFunctor _ j).obj
          ((Mod.extendScalars (integersModPowReduction Z ℓ E.1 (m + 1))).leftDerivedFunctor.obj
            Y)) := fun m ↦
    finite_hom_singleRegular_shift _ Z _ (hfin m)
  have hinst : ∀ m : ℕ, Finite ((shiftFunctor _ (1 : ℤ)).obj (S.functor.obj U) ⟶
      (Mod.comap (integersModPowReduction Z ℓ E.1 (m + 1))).mapDerivedCategory.obj
        ((Mod.extendScalars (integersModPowReduction Z ℓ E.1 (m + 1))).leftDerivedFunctor.obj
          Y)) := fun m ↦
    have := finite_hom_shift_singleRegular_comap
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E.1 (m + 1)) Z _ (hW m) (-n + 1)
    Finite.of_equiv _ (((shiftFunctorAdd _ (-n) 1).app U).homCongr (Iso.refl _))
  let φ : ℤ_[ℓ] →+* MonObj.Γ (Profinite.padicIntegersRingObj.{u} ℓ E.1) :=
    (padicIntegersConstRingHom ℓ E).comp (padicIntToIntegers ℓ E.1)
  refine Langlands.Algebra.finite_of_padicInt_of_addEquiv ℓ φ e' ?_ ?_
  · exact fun x hx ↦ eq_zero_of_forall_exists_eq_pow_zsmul (K := S.functor.obj U) (L := Y) hY hx
  · have h1 : Finite (S.functor.obj U ⟶
        (Mod.comap (integersModPowReduction Z ℓ E.1 (0 + 1))).mapDerivedCategory.obj
          ((Mod.extendScalars (integersModPowReduction Z ℓ E.1 (0 + 1))).leftDerivedFunctor.obj
            Y)) :=
      finite_hom_shift_singleRegular_comap
        (Profinite.padicIntegersRingObjToIntegersModPow ℓ E.1 (0 + 1)) Z _ (hW 0) (-n)
    refine Langlands.Algebra.exists_finite_cover_of_ker (hG := h1) (ℓ : ℤ)
      (Preadditive.rightComp _ ((Mod.derivedExtendMapDerivedCategoryAdjunction
        (integersModPowReduction Z ℓ E.1 (0 + 1))).unit.app Y)) fun x hx ↦ ?_
    exact exists_eq_zsmul_of_comp_eq_zero _ _ _
      (integersModPowReduction_distinguished ℓ E.1 (0 + 1) Y) x hx (ℓ : ℤ) (pow_one _)

/-- `DerivedCompleteSectionsFiniteStatement` holds: it is
`moduleFinite_homology_coefficientSections_of_derivedCompleteIntegers`. -/
theorem derivedCompleteSectionsFinite : DerivedCompleteSectionsFiniteStatement.{u} :=
  fun _ _ _ _ Y hY hfin n ↦
    moduleFinite_homology_coefficientSections_of_derivedCompleteIntegers Y hY hfin n

end Integral

end Langlands.Henniart.Laumon
