import Langlands.Correspondence.Laumon.FiniteStalkSections
import Langlands.Correspondence.Laumon.CohomologySheafConstructible
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseStrictlyHenselian
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelPointTrace
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelEquivalenceFunctoriality
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.IntegralLisseLocalStructureAux
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp

/-!
# Coefficient sections at a separably closed point

The adjunction for a scheme morphism identifies the sections of a direct image with
sections on its source. At a separably closed point the regular module is projective, so
coefficient sections commute with cohomology.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- Sections over `X` of the image under a right adjoint `G` are sections over `Y` when
`F X ≅ Y` compatibly with the actions of `R`. -/
def coyonedaSectionsCompRightAdjointIso
    {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D] [Preadditive C] [Preadditive D]
    {R : Type w} [Ring R] {X : C} {Y : D} {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    (adj : F ⊣ G) (cX : R →+* (End X)ᵐᵒᵖ) (cY : R →+* (End Y)ᵐᵒᵖ)
    (e : F.obj X ≅ Y) (he : ∀ a, e.inv ≫ F.map (cX a).unop.asHom = (cY a).unop.asHom ≫ e.inv) :
    G ⋙ coyonedaSections cX ≅ coyonedaSections cY := by
  refine NatIso.ofComponents (fun M ↦ ?_) (fun {M N} f ↦ ?_)
  · let φ : ((G ⋙ coyonedaSections cX).obj M) →ₗ[R] ((coyonedaSections cY).obj M) :=
      { toFun := fun (m : X ⟶ G.obj M) ↦ (e.inv ≫ (adj.homEquiv X M).symm m : Y ⟶ M)
        map_add' := fun (a b : X ⟶ G.obj M) ↦ by
          change e.inv ≫ (adj.homEquiv X M).symm (a + b) =
            e.inv ≫ (adj.homEquiv X M).symm a + e.inv ≫ (adj.homEquiv X M).symm b
          simp only [Adjunction.homEquiv_counit, F.map_add, Preadditive.add_comp,
            Preadditive.comp_add]
        map_smul' := fun a (m : X ⟶ G.obj M) ↦ by
          change e.inv ≫ (adj.homEquiv X M).symm ((cX a).unop.asHom ≫ m) =
            (cY a).unop.asHom ≫ e.inv ≫ (adj.homEquiv X M).symm m
          rw [adj.homEquiv_naturality_left_symm, ← Category.assoc, he, Category.assoc] }
    let h := (adj.homEquiv X M).symm.trans (Iso.homCongr e (Iso.refl M))
    have hb : Function.Bijective φ := by
      change Function.Bijective (fun m : X ⟶ G.obj M ↦ e.inv ≫ (adj.homEquiv X M).symm m)
      convert h.bijective using 1
      funext m
      simp [h, Iso.homCongr_apply]
    exact (LinearEquiv.ofBijective φ hb).toModuleIso
  · ext m
    exact congrArg (e.inv ≫ ·) (adj.homEquiv_naturality_right_symm m f) |>.trans
      (Category.assoc _ _ _).symm

section CoefficientSections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Coefficient sections are invariant under direct image, by adjunction and the identification
of the pullback of the regular module with the regular module on the source. -/
def lowerStarCompCoefficientSectionsIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (f)_*⟦Λ⟧ ⋙ condensedRingCoefficientSections Λ Y ≅ condensedRingCoefficientSections Λ X := by
  refine coyonedaSectionsCompRightAdjointIso (upperStarLowerStarAdjunction Λ f) _ _
    (upperStarRegularIso Λ f) ?_
  intro a
  change (upperStarRegularIso Λ f).inv ≫ (f)^*⟦Λ⟧.map (constRegularEnd Λ Y a.hom) =
    constRegularEnd Λ X a.hom ≫ (upperStarRegularIso Λ f).inv
  rw [← upperStar_constRegularEnd Λ f a.hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Derived coefficient sections after derived direct image agree with the derived coefficient
sections on the source. -/
def rightDerivedLowerStarCompCoefficientSectionsIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    R((f)_*⟦Λ⟧) ⋙ (condensedRingCoefficientSections Λ Y).rightDerivedFunctor ≅
      (condensedRingCoefficientSections Λ X).rightDerivedFunctor := by
  letI := (upperStarLowerStarAdjunction Λ f).preservesKInjectiveComplexes
  exact Functor.rightDerivedFunctorCompIso' _ _ (lowerStarCompCoefficientSectionsIso Λ f)

end CoefficientSections

section Point

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F] (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F)

/-- On a separably closed point the coefficient sections are exact, so they commute with the
cohomology of complexes: `Hⁿ(-) ⋙ Γ ≅ RΓ ⋙ Hⁿ(-)`. -/
def pointCoefficientSectionsHomologyIso (n : ℤ) :
    DerivedCategory.homologyFunctor _ n ⋙ condensedRingCoefficientSections Λ (Spec (.of F)) ≅
      (condensedRingCoefficientSections Λ (Spec (.of F))).rightDerivedFunctor ⋙
        DerivedCategory.homologyFunctor _ n := by
  let := hF.toField
  have : Projective (Mod.regular (condensedRingObj Λ (Spec (.of F)))) :=
    projective_regular_of_isSepClosed (k := F) _
  exact Functor.rightDerivedFunctorHomologyFunctorIso _ n

/-- **Stalk sections on a separably closed point.** For `π : Spec F ⟶ Spec ℤ` with `F`
separably closed, the `n`-th cohomology of `RΓ(Spec ℤ, Rπ_* D)` is, as a module over `Γ(Λ)`,
the module of coefficient sections `Hom(Λ_F, Hⁿ D)`. -/
def pointSectionsCohomologyIso
    (D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))) (n : ℤ) :
    pointSectionsCohomology Λ D n ≅
      (condensedRingCoefficientSections Λ (Spec (.of F))).obj
        ((DerivedCategory.homologyFunctor _ n).obj D) :=
  (DerivedCategory.homologyFunctor _ n).mapIso
      ((rightDerivedLowerStarCompCoefficientSectionsIso Λ (toSpecZ (Spec (.of F)))).app D) ≪≫
    ((pointCoefficientSectionsHomologyIso Λ hF hsep n).app D).symm

/-- On a separably closed point, the coefficient sections of the regular module object `Λ_F`
are free of rank one over `Γ(Λ)`, generated by the identity: the endomorphisms of `Λ_F` are the
multiplications by the constants. -/
def regularCoefficientSectionsLinearEquiv :
    Γ Λ ≃ₗ[Γ Λ] (condensedRingCoefficientSections Λ (Spec (.of F))).obj
      (Mod.regular (condensedRingObj Λ (Spec (.of F)))) := by
  let M := (condensedRingCoefficientSections Λ (Spec (.of F))).obj
    (Mod.regular (condensedRingObj Λ (Spec (.of F))))
  let f := LinearMap.toSpanSingleton (Γ Λ) M (𝟙 _)
  refine LinearEquiv.ofBijective f ?_
  have hf : ⇑f = End.homEquiv ∘ (Mod.regularEndRingHom.comp
      (condensedRingScalarSections Λ (Spec (.of F)))) := by
    funext a
    change constRegularEnd Λ (Spec (.of F)) a.hom ≫ 𝟙 _ =
      constRegularEnd Λ (Spec (.of F)) a.hom
    exact Category.comp_id _
  rw [hf]
  let := hF.toField
  have := isEquivalence_upperStarFromPointMod (Ω := F) Λ
  have hE := (upperStarFromPoint (Spec (.of F))).bijective_regularEndRingHom_comp_mapFunctor Λ
    (Functor.FullyFaithful.ofFullyFaithful (upperStarFromPointMod Λ (Spec (.of F))))
  exact End.homEquiv.bijective.comp hE

/-- On a separably closed point, the coefficient sections of the free module object `Λ_F^r` are
free of rank `r` over `Γ(Λ)`. -/
def biproductRegularCoefficientSectionsLinearEquiv (r : ℕ) :
    (condensedRingCoefficientSections Λ (Spec (.of F))).obj
        (⨁ fun _ : Fin r ↦ Mod.regular (condensedRingObj Λ (Spec (.of F)))) ≃ₗ[Γ Λ]
      (Fin r → Γ Λ) := by
  let R := Γ Λ
  let M := (condensedRingCoefficientSections Λ (Spec (.of F))).obj
    (Mod.regular (condensedRingObj Λ (Spec (.of F))))
  let e : M ≃ₗ[R] R := (regularCoefficientSectionsLinearEquiv Λ hF hsep).symm
  let ePi : (Fin r → M) ≃ₗ[R] (Fin r → R) :=
    LinearEquiv.piCongrRight (R := R) (φ := fun _ : Fin r ↦ ↑M) (ψ := fun _ : Fin r ↦ R)
      (fun _ ↦ e)
  exact ((condensedRingCoefficientSections Λ (Spec (.of F))).mapBiproduct _ ≪≫
      ModuleCat.biproductIsoPi _).toLinearEquiv.trans
    ePi

end Point

section Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

private theorem finite_finrank_of_linearEquiv_fin_fun {R M : Type*}
    [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] {r : ℕ}
    (e : M ≃ₗ[R] (Fin r → R)) :
    Module.Finite R M ∧ Module.finrank R M = r :=
  ⟨(Module.Finite.equiv_iff e).2 inferInstance, e.finrank_eq.trans (Module.finrank_fin_fun R)⟩

/-- The ring of global sections of `ℚ̲̄_ℓ` is nontrivial. -/
theorem nontrivial_Γ_padicAlgClRingObj : Nontrivial (Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
  refine ⟨0, 1, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ ?_⟩
  have h' := congrArg (Mod.regularEndRingHom (R := Profinite.padicAlgClRingObj.{u} ℓ)) h
  simpa only [map_zero, map_one] using h'.symm

/-- On a separably closed point, the coefficient sections of the module object of an `ℓ`-adic
sheaf `N ≅ ℚ̄_ℓʳ` are free of rank `r` over `Γ(ℚ̲̄_ℓ)`. -/
theorem finite_finrank_coefficientSections_of_iso_biproduct
    {F : Type u} [CommRing F]
    (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F)
    {N : AdicSheaf ℓ (Spec (.of F))} {r : ℕ}
    (e : N ≅ ⨁ fun _ : Fin r ↦ AdicSheaf.unit ℓ (Spec (.of F))) :
    Module.Finite (Γ (Profinite.padicAlgClRingObj.{u} ℓ))
        ((condensedRingCoefficientSections (Profinite.padicAlgClRingObj.{u} ℓ)
          (Spec (.of F))).obj ((adicSheafEquivCondensedMod ℓ (Spec (.of F))).functor.obj N)) ∧
      Module.finrank (Γ (Profinite.padicAlgClRingObj.{u} ℓ))
        ((condensedRingCoefficientSections (Profinite.padicAlgClRingObj.{u} ℓ)
          (Spec (.of F))).obj ((adicSheafEquivCondensedMod ℓ (Spec (.of F))).functor.obj N)) =
        r := by
  have := nontrivial_Γ_padicAlgClRingObj.{u} ℓ
  let E := (adicSheafEquivCondensedMod ℓ (Spec (.of F))).functor
  let e' : E.obj N ≅ ⨁ fun _ : Fin r ↦
      Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) (Spec (.of F))) :=
    E.mapIso e ≪≫ E.mapBiproduct _ ≪≫
      biproduct.mapIso fun _ ↦ adicSheafEquivCondensedModUnitIso ℓ (Spec (.of F))
  let φ := ((condensedRingCoefficientSections (Profinite.padicAlgClRingObj.{u} ℓ)
      (Spec (.of F))).mapIso e').toLinearEquiv.trans
    (biproductRegularCoefficientSectionsLinearEquiv Λℓ hF hsep r)
  exact finite_finrank_of_linearEquiv_fin_fun φ

/-- The global sections of an `ℓ`-adic sheaf `N ≅ ℚ̄_ℓʳ` on the spectrum of a field have
dimension `r`. -/
theorem finrank_adicGlobalSections_of_iso_biproduct
    {F : Type u} [CommRing F]
    (hF : IsField F)
    {N : AdicSheaf ℓ (Spec (.of F))} {r : ℕ}
    (e : N ≅ ⨁ fun _ : Fin r ↦ AdicSheaf.unit ℓ (Spec (.of F))) :
    Module.finrank (PadicAlgCl ℓ) ((adicGlobalSectionsModule ℓ (Spec (.of F))).obj N) = r := by
  let := hF.toField
  have : ConnectedSpace (Spec (.of F)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum F))
  let G := adicGlobalSectionsModule ℓ (Spec (.of F))
  have h1 : Module.finrank (PadicAlgCl ℓ)
      (G.obj (AdicSheaf.unit ℓ (Spec (.of F)))) = 1 :=
    finrank_globalSections_adicConstantSheaf _
  have : ∀ i : Fin r, Module.Finite (PadicAlgCl ℓ)
      ((G.obj ∘ fun _ : Fin r ↦ AdicSheaf.unit ℓ (Spec (.of F))) i) :=
    fun _ ↦ Module.finite_of_finrank_eq_succ h1
  let φ := (G.mapIso e ≪≫ G.mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv
  rw [φ.finrank_eq, Module.finrank_pi_fintype]
  simp only [Function.comp_apply, h1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_id]
  exact Nat.mul_one r

/-- The cohomology sheaf of the derived pullback is the module object of the pullback of the
corresponding adic cohomology sheaf. -/
def homologyLeftDerivedUpperStarAdicIso {X Y : Scheme.{u}} (t : Y ⟶ X)
    (K : Dᵇc(X)⟦Λℓ⟧) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj (L((t)^*⟦Λℓ⟧).obj K.obj) ≅
      (adicSheafEquivCondensedMod ℓ Y).functor.obj
        ((t)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K n)) :=
  (((t)^*⟦Λℓ⟧.mapDerivedCategoryHomologyFunctorIso n ≪≫
      Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory Λℓ t).symm _).app
        K.obj).symm ≪≫
    (t)^*⟦Λℓ⟧.mapIso ((adicSheafEquivCondensedMod ℓ X).counitIso.app _).symm ≪≫
    ((adicUpperStarCompCondensedModIso ℓ t).app (curveCohomologySheaf ℓ X K n)).symm

end Adic

/-- At a separably closed point of a Noetherian scheme, the coefficient cohomology of the
stalk of a bounded constructible complex is a finite module. Its rank is the geometric
stalk dimension of the adic cohomology sheaf in the same degree. -/
def GeometricPointCoefficientSectionsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {F : Type u} [CommRing F] (hF : IsField F), (letI := hF.toField; IsSepClosed F) →
    let Λℓ := Profinite.padicAlgClRingObj.{u} ℓ
    ∀ (t : Spec (.of F) ⟶ X) (K : Dᵇc(X)⟦Λℓ⟧) (n : ℤ),
      Module.Finite (Γ Λℓ) (pointSectionsCohomology Λℓ (L((t)^*⟦Λℓ⟧).obj K.obj) n) ∧
        Module.finrank (Γ Λℓ) (pointSectionsCohomology Λℓ (L((t)^*⟦Λℓ⟧).obj K.obj) n) =
          (letI := hF.toField; geometricStalkDimension (curveCohomologySheaf ℓ X K n) t)

theorem finite_finrank_pointSectionsCohomology_leftDerivedUpperStar :
    GeometricPointCoefficientSectionsStatement.{u} := by
  intro ℓ hℓ X hX F hRing hF hsep Λℓ t K n
  let := hF.toField
  have := IsStrictlyHenselianLocalRing.of_isSepClosed F
  obtain ⟨r, ⟨e⟩⟩ :=
    IsAdicLisseSheaf.exists_iso_biproduct_unit_of_isStrictlyHenselian
      (isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField ℓ t K n)
  obtain ⟨hFinite, hRank⟩ := finite_finrank_coefficientSections_of_iso_biproduct ℓ hF hsep e
  let φ := (pointSectionsCohomologyIso Λℓ hF hsep _ n ≪≫
    (condensedRingCoefficientSections Λℓ (Spec (.of F))).mapIso
      (homologyLeftDerivedUpperStarAdicIso ℓ t K n)).toLinearEquiv
  have hDim := finrank_adicGlobalSections_of_iso_biproduct ℓ hF e
  have hφFinite := (Module.Finite.equiv_iff φ).2 hFinite
  exact ⟨hφFinite, φ.finrank_eq.trans (hRank.trans hDim.symm)⟩

end Langlands.Henniart.Laumon
