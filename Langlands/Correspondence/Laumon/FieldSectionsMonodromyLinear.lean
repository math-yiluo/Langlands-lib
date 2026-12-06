import Langlands.Correspondence.Laumon.FieldSectionsMonodromyHom
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalar
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelDerived

/-!
# Linearity of the identification of sections over a separable closure with a stalk

The identification `fieldSectionsMonodromyHom` of morphisms `u : Lπ^*(Λ[-n]) ⟶ Lq^* C` on
`Spec Ω` with the stalk of a lisse sheaf `G` at the geometric point `Spec Ω̄ ⟶ Spec K` is additive
(`fieldSectionsMonodromyHom_add`), and it carries the precomposition of `u` with the multiplication
by a constant scalar `c ∈ ℚ̄_ℓ` on `Lπ^*(Λ[-n])` to the multiplication by `c` on the stalk
(`fieldSectionsMonodromyHom_smul`). Each step of its construction is additive and commutes with
the scalars in the same way.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] CategoryTheory.catToReflQuiver

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [local instance 30000] AlgebraicGeometry.ProEtale.CondensedRing.monoidal_upperStar

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Chase

variable {𝒞 : Type*} [Category 𝒞]

/-- A three-step chase: an endomorphism `d` commuting with a composite of three morphisms through
intermediate endomorphisms. -/
theorem comp_comp_comp_comp_eq_of_comm {P₀ P₁ P₂ P₃ : 𝒞} {e₁ : P₀ ⟶ P₁} {e₂ : P₁ ⟶ P₂}
    {e₃ : P₂ ⟶ P₃} {r : P₀ ⟶ P₀} {b : P₁ ⟶ P₁} {c : P₂ ⟶ P₂} {d : P₃ ⟶ P₃}
    (h₁ : r ≫ e₁ = e₁ ≫ b) (h₂ : b ≫ e₂ = e₂ ≫ c) (h₃ : c ≫ e₃ = e₃ ≫ d) :
    ((e₁ ≫ e₂) ≫ e₃) ≫ d = r ≫ (e₁ ≫ e₂) ≫ e₃ := by
  calc ((e₁ ≫ e₂) ≫ e₃) ≫ d = e₁ ≫ e₂ ≫ (c ≫ e₃) := by
        simp only [Category.assoc]; rw [← h₃]
    _ = e₁ ≫ (b ≫ e₂) ≫ e₃ := by rw [← Category.assoc e₂, ← h₂]
    _ = (r ≫ e₁) ≫ e₂ ≫ e₃ := by rw [h₁]; simp only [Category.assoc]
    _ = r ≫ (e₁ ≫ e₂) ≫ e₃ := by simp only [Category.assoc]

/-- A morphism `a` intertwining `r` and `d` intertwines `r` with `d ≫ y`, followed by `z`. -/
theorem comp_comp_eq_comp_of_comm {A B C D : 𝒞} {a : A ⟶ B} {r : A ⟶ A} {d : B ⟶ B}
    {y dy : B ⟶ C} {z : C ⟶ D} (h : a ≫ d = r ≫ a) (hdy : dy = d ≫ y) :
    a ≫ dy ≫ z = r ≫ a ≫ y ≫ z := by
  subst hdy
  simp only [← Category.assoc]
  rw [h]

end Chase

section Transport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

variable {Y Y' S : Scheme.{u}}

/-- Transport is additive. -/
theorem schemeSectionsTransport_add (φ : Y' ⟶ Y) {a : Y ⟶ S} {a' : Y' ⟶ S} (h : φ ≫ a = a')
    (n : ℤ) {C : DΛ[Λ, S]} (w w' : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsTransport Λ φ h n (w + w') =
      schemeSectionsTransport Λ φ h n w + schemeSectionsTransport Λ φ h n w' :=
  (congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ h).inv.app C)
    (schemeSectionsRestrict_add Λ φ n w w')).trans (Preadditive.add_comp _ _ _ _ _ _)

/-- Transport commutes with precomposition by the pullback of an endomorphism of `Λ[-n]`. -/
theorem schemeSectionsTransport_precomp (φ : Y' ⟶ Y) {a : Y ⟶ S} {a' : Y' ⟶ S}
    (h : φ ≫ a = a') (n : ℤ) (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n) {C : DΛ[Λ, S]}
    (w : schemeSectionsUnit Λ Y n ⟶ L((a)^*⟦Λ⟧).obj C) :
    schemeSectionsTransport Λ φ h n (L((toSpecZ Y)^*⟦Λ⟧).map m ≫ w) =
      L((toSpecZ Y')^*⟦Λ⟧).map m ≫ schemeSectionsTransport Λ φ h n w :=
  (congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ h).inv.app C)
    (schemeSectionsRestrict_precomp Λ φ n m w)).trans (Category.assoc _ _ _)

end Transport

section PointUnit

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

variable {F : Type u} [Field F] [IsSepClosed F]

omit [IsSepClosed F] in
/-- Under `Hⁿ(Lπ^*(Λ[-n])) ≅ Λ_P` on a separably closed point `P`, `Hⁿ` of the multiplication by
a constant scalar `s` is the multiplication by `s`. -/
theorem homologyPointUnitIso_inv_comp_map_pointUnitScalar (n : ℤ) (s : MonObj.Γ Λ) :
    (homologyPointUnitIso (F := F) Λ n).inv ≫
        (DerivedCategory.homologyFunctor _ n).map (pointUnitScalar n s) =
      (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) s)).asHom ≫
        (homologyPointUnitIso (F := F) Λ n).inv := by
  have h₁ := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F)))) 0).inv.naturality
    (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) s)).asHom
  have h₂ := ((DerivedCategory.homologyFunctor _ 0).shiftIso (-n) n 0 (neg_add_cancel n)).inv.naturality
    ((DerivedCategory.singleFunctor _ 0).map
      (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) s)).asHom)
  have h₃ := pointUnitShiftIso_inv_comp_map (F := F) Λ n s
  have h₃' : (DerivedCategory.homologyFunctor _ n).map ((shiftFunctor _ (-n)).map
        ((DerivedCategory.singleFunctor _ 0).map
          (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) s)).asHom)) ≫
        (DerivedCategory.homologyFunctor _ n).map (pointUnitShiftIso (F := F) Λ n).inv =
      (DerivedCategory.homologyFunctor _ n).map (pointUnitShiftIso (F := F) Λ n).inv ≫
        (DerivedCategory.homologyFunctor _ n).map (pointUnitScalar n s) :=
    ((DerivedCategory.homologyFunctor _ n).map_comp _ _).symm.trans
      ((congrArg (DerivedCategory.homologyFunctor _ n).map h₃.symm).trans
        ((DerivedCategory.homologyFunctor _ n).map_comp _ _))
  exact comp_comp_comp_comp_eq_of_comm h₁ h₂ h₃'

end PointUnit

section SepClosed

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable {F : Type u} [Field F] [IsSepClosed F] {T : Scheme.{u}} (x : Spec (.of F) ⟶ T) (n : ℤ)

omit [IsSepClosed F] in
/-- `sepClosedSectionsHomology` is additive. -/
theorem sepClosedSectionsHomology_add (N : DΛ[Λℓ, T])
    (v v' : schemeSectionsUnit Λℓ (Spec (.of F)) n ⟶ L((x)^*⟦Λℓ⟧).obj N) :
    sepClosedSectionsHomology ℓ x n N (v + v') =
      sepClosedSectionsHomology ℓ x n N v + sepClosedSectionsHomology ℓ x n N v' := by
  unfold sepClosedSectionsHomology
  rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

omit [IsSepClosed F] in
/-- `sepClosedSectionsHomology` carries the precomposition with the multiplication by a constant
scalar `s` to the precomposition with the multiplication by `s` on the unit. -/
theorem sepClosedSectionsHomology_precomp (N : DΛ[Λℓ, T]) (s : MonObj.Γ Λℓ)
    (v : schemeSectionsUnit Λℓ (Spec (.of F)) n ⟶ L((x)^*⟦Λℓ⟧).obj N) :
    sepClosedSectionsHomology ℓ x n N (pointUnitScalar n s ≫ v) =
      (Mod.regularEndRingHom (condensedRingScalarSections Λℓ (Spec (.of F)) s)).asHom ≫
        sepClosedSectionsHomology ℓ x n N v := by
  unfold sepClosedSectionsHomology
  exact comp_comp_eq_comp_of_comm (homologyPointUnitIso_inv_comp_map_pointUnitScalar Λℓ n s)
    ((DerivedCategory.homologyFunctor _ n).map_comp _ _)

end SepClosed

section Adic

variable {ℓ : ℕ} [Fact ℓ.Prime] {S T : Scheme.{u}}

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- The constant scalar `c ∈ ℚ̄_ℓ` of `Λ_S` in the two spellings. -/
theorem condensedRingScalarSections_padicAlgCl (S : Scheme.{u}) (c : PadicAlgCl ℓ) :
    condensedRingScalarSections Λℓ S (Profinite.PadicAlgCl.constRingHom ℓ c) =
      CondensedRing.constRingHom Λℓ (Profinite.PadicAlgCl.constRingHom ℓ) S c :=
  rfl

/-- `adicSectionOfCondensedSection` is additive. -/
theorem adicSectionOfCondensedSection_add (x : S ⟶ T) (H : AdicSheaf ℓ T)
    (s s' : 𝟙ₘ ⟶ (x)^*⟦Λℓ⟧.obj ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    adicSectionOfCondensedSection x H (s + s') =
      adicSectionOfCondensedSection x H s + adicSectionOfCondensedSection x H s' := by
  apply (adicSheafEquivCondensedMod ℓ S).fullyFaithfulFunctor.map_injective
  rw [Functor.map_add]
  simp only [adicSectionOfCondensedSection, Functor.FullyFaithful.map_preimage,
    Preadditive.add_comp, Preadditive.comp_add]

/-- `adicSectionOfCondensedSection` carries the multiplication by `c ∈ ℚ̄_ℓ` on the unit module
object to the multiplication by `c` on the unit `ℓ`-adic sheaf. -/
theorem adicSectionOfCondensedSection_smul (x : S ⟶ T) (H : AdicSheaf ℓ T) (c : PadicAlgCl ℓ)
    (s : 𝟙ₘ ⟶ (x)^*⟦Λℓ⟧.obj ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    adicSectionOfCondensedSection x H
        ((Mod.regularEndRingHom (condensedRingScalarSections Λℓ S
          (Profinite.PadicAlgCl.constRingHom ℓ c))).asHom ≫ s) =
      AdicSheaf.smul (ULift.up c) _ ≫ adicSectionOfCondensedSection x H s := by
  have hu := adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom (l := ℓ) S c
  rw [← adicSheafEquivCondensedModTensorUnitIso_eq] at hu
  rw [condensedRingScalarSections_padicAlgCl]
  apply (adicSheafEquivCondensedMod ℓ S).fullyFaithfulFunctor.map_injective
  rw [adicSectionOfCondensedSection, adicSectionOfCondensedSection, Functor.map_comp,
    Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage, ← hu]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The global section of `c • v` is `c` times the global section of `v`, for the multiplication
by `c ∈ ℚ̄_ℓ` on the unit. -/
theorem adicGlobalSectionOfHom_smul_comp {Z : Scheme.{u}} {M : AdicSheaf ℓ Z}
    (v : AdicSheaf.unit ℓ Z ⟶ M) (c : PadicAlgCl ℓ) :
    adicGlobalSectionOfHom (AdicSheaf.smul (ULift.up c) _ ≫ v) = c • adicGlobalSectionOfHom v := by
  rw [AdicSheaf.smul_comp, adicGlobalSectionOfHom_comp_smul]

end Adic

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "x̄" => fieldGeometricPoint' K Ω

/-- `fieldSectionsCondensedSection` is additive. -/
theorem fieldSectionsCondensedSection_add (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (u u' : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsCondensedSection ℓ K Ω C G n φ (u + u') =
      fieldSectionsCondensedSection ℓ K Ω C G n φ u +
        fieldSectionsCondensedSection ℓ K Ω C G n φ u' := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have e₁ := schemeSectionsTransport_add Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
    (specFieldMap_comp_specFieldMap K Ω) n u u'
  have e₂ := sepClosedSectionsHomology_add ℓ x̄ n C
    (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
      (specFieldMap_comp_specFieldMap K Ω) n u)
    (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
      (specFieldMap_comp_specFieldMap K Ω) n u')
  unfold fieldSectionsCondensedSection
  rw [e₁, e₂]
  exact Preadditive.add_comp _ _ _ _ _ _

omit [IsSepClosure K Ω] in
/-- `fieldSectionsCondensedSection` carries the precomposition with the multiplication by
`c ∈ ℚ̄_ℓ` on `Lπ^*(Λ[-n])` to the precomposition with the multiplication by `c` on the unit. -/
theorem fieldSectionsCondensedSection_smul (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (c : PadicAlgCl ℓ)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsCondensedSection ℓ K Ω C G n φ
        (pointUnitScalar (F := Ω) n (Profinite.PadicAlgCl.constRingHom ℓ c) ≫ u) =
      (Mod.regularEndRingHom (condensedRingScalarSections Λℓ
          (Spec (@CommRingCat.of (AlgebraicClosure Ω) Field.toCommRing))
          (Profinite.PadicAlgCl.constRingHom ℓ c))).asHom ≫
        fieldSectionsCondensedSection ℓ K Ω C G n φ u := by
  have e₁ := schemeSectionsTransport_precomp Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
    (specFieldMap_comp_specFieldMap K Ω) n
    ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
      (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) u
  have e₂ := sepClosedSectionsHomology_precomp ℓ x̄ n C (Profinite.PadicAlgCl.constRingHom ℓ c)
    (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
      (specFieldMap_comp_specFieldMap K Ω) n u)
  unfold fieldSectionsCondensedSection
  rw [e₁, e₂]
  exact Category.assoc _ _ _

/-- `fieldSectionsMonodromyHom` is additive. -/
theorem fieldSectionsMonodromyHom_add (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (u u' : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsMonodromyHom ℓ K Ω C G n φ (u + u') =
      fieldSectionsMonodromyHom ℓ K Ω C G n φ u + fieldSectionsMonodromyHom ℓ K Ω C G n φ u' := by
  have e₁ := fieldSectionsCondensedSection_add ℓ K Ω C G n φ u u'
  have e₂ := adicSectionOfCondensedSection_add x̄ G.obj
    (fieldSectionsCondensedSection ℓ K Ω C G n φ u)
    (fieldSectionsCondensedSection ℓ K Ω C G n φ u')
  have e₃ := globalSectionOfModHom_add
    (adicSectionOfCondensedSection x̄ G.obj (fieldSectionsCondensedSection ℓ K Ω C G n φ u))
    (adicSectionOfCondensedSection x̄ G.obj (fieldSectionsCondensedSection ℓ K Ω C G n φ u'))
  unfold fieldSectionsMonodromyHom adicGlobalSectionOfHom
  rw [e₁, e₂]
  exact e₃

omit [IsSepClosure K Ω] in
/-- **Scalars.** `fieldSectionsMonodromyHom` carries the precomposition with the multiplication
by `c ∈ ℚ̄_ℓ` on `Lπ^*(Λ[-n])` to the multiplication by `c` on the stalk. -/
theorem fieldSectionsMonodromyHom_smul (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (c : PadicAlgCl ℓ)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsMonodromyHom ℓ K Ω C G n φ
        (pointUnitScalar (F := Ω) n (Profinite.PadicAlgCl.constRingHom ℓ c) ≫ u) =
      c • fieldSectionsMonodromyHom ℓ K Ω C G n φ u := by
  have e₁ := fieldSectionsCondensedSection_smul ℓ K Ω C G n φ c u
  have e₂ := adicSectionOfCondensedSection_smul x̄ G.obj c
    (fieldSectionsCondensedSection ℓ K Ω C G n φ u)
  have e₃ := adicGlobalSectionOfHom_smul_comp
    (adicSectionOfCondensedSection x̄ G.obj (fieldSectionsCondensedSection ℓ K Ω C G n φ u)) c
  unfold fieldSectionsMonodromyHom
  rw [e₁, e₂]
  exact e₃

end Field

end Langlands.Henniart.Laumon
