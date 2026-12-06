import Langlands.Correspondence.Laumon.SepClosedSectionsHomology
import Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace

/-!
# Derived sections over a separable closure and the stalk of a lisse sheaf

Let `K` be a field with separable closure `Ω`, `C` a complex on `Spec K` with `ℚ̄_ℓ`-coefficients
and `G` a lisse `ℓ`-adic sheaf on `Spec K` with `φ : Hⁿ(C) ≅ G` (through the equivalence of
`ℓ`-adic sheaves with module objects). Morphisms `Lπ^*(Λ[-n]) ⟶ Lq^* C` on `Spec Ω`, for
`q : Spec Ω ⟶ Spec K`, are identified with the stalk of `G` at the geometric point
`Spec Ω̄ ⟶ Spec K` (`fieldSectionsMonodromyHom`, bijective), and the canonical action of
`Spec σ` for `σ ∈ Gal(Ω/K)` corresponds to the monodromy action of `σ`.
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

section Restriction

/-! ### Restriction from a separably closed field to its algebraic closure -/

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- Coefficient sections over a separably closed field invert the unit of the adjunction for
the inclusion into its algebraic closure. -/
theorem isIso_coefficientSections_algebraicClosure_unit
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of Ω))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of Ω)))) :
    IsIso ((condensedRingCoefficientSections Λ (Spec (.of Ω))).map
      ((upperStarLowerStarAdjunction Λ (specFieldMap Ω (AlgebraicClosure Ω))).unit.app M)) := by
  have := IsStrictlyHenselianLocalRing.of_isSepClosed Ω
  have : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  exact isIso_coefficientSections_unit Λ (specFieldMap Ω (AlgebraicClosure Ω))
    (Subsingleton.elim _ _) M

/-- The same unit for the derived adjunction, after derived direct image to `Spec ℤ` and derived
coefficient sections. -/
theorem isIso_specZCoefficientSections_algebraicClosure_unit (F : DΛ[Λ, Spec (.of Ω)]) :
    IsIso ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
      (R((toSpecZ (Spec (.of Ω)))_*⟦Λ⟧).map
        ((derivedUpperStarLowerStarAdjunction Λ
          (specFieldMap Ω (AlgebraicClosure Ω))).unit.app F))) :=
  (isIso_iff_of_comm_sq
    ((rightDerivedLowerStarCompCoefficientSectionsIso Λ (toSpecZ (Spec (.of Ω)))).hom.naturality
      ((derivedUpperStarLowerStarAdjunction Λ (specFieldMap Ω (AlgebraicClosure Ω))).unit.app F))
    (NatIso.hom_app_isIso _ _) (NatIso.hom_app_isIso _ _)).2
    (isIso_rightDerivedCoefficientSections_map_derivedUnit Λ _
      (isIso_coefficientSections_algebraicClosure_unit Λ Ω) F)

/-- Transport from a separably closed field to its algebraic closure is bijective. -/
theorem bijective_schemeSectionsTransport_algebraicClosure {S : Scheme.{u}}
    {a : Spec (.of Ω) ⟶ S} {a' : Spec (.of (AlgebraicClosure Ω)) ⟶ S}
    (h : specFieldMap Ω (AlgebraicClosure Ω) ≫ a = a') (n : ℤ) (C : DΛ[Λ, S]) :
    Function.Bijective (schemeSectionsTransport Λ (specFieldMap Ω (AlgebraicClosure Ω)) h n
      (C := C)) :=
  (bijective_comp_iso_hom ((leftDerivedUpperStarCompOfEq Λ h).app C).symm).comp
    (bijective_schemeSectionsRestrict Λ _ n _
      (isIso_specZCoefficientSections_algebraicClosure_unit Λ Ω (L((a)^*⟦Λ⟧).obj C)))

end Restriction

section Naturality

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The pullback of global sections is natural in the module. -/
theorem upperStarSectionMap_comp_map {S T B : Scheme.{u}} (a : S ⟶ T) {b : T ⟶ B} {t : S ⟶ B}
    (h : a ≫ b = t)
    {N N' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B)}
    (f : N ⟶ N') (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    upperStarSectionMap Λ a h N w ≫ (t)^*⟦Λ⟧.map f =
      upperStarSectionMap Λ a h N' (w ≫ (b)^*⟦Λ⟧.map f) := by
  subst h
  have hn := (upperStarComp Λ a b).inv.naturality f
  rw [Functor.comp_map] at hn
  rw [upperStarSectionMap, upperStarSectionMap, eqToHom_refl, eqToHom_refl, Category.comp_id,
    Category.comp_id, Functor.map_comp]
  simp only [Category.assoc]
  rw [hn]

end Naturality

section Adic

/-! ### Global sections of the two models of an `ℓ`-adic sheaf -/

variable {ℓ : ℕ} [Fact ℓ.Prime] {S T : Scheme.{u}}

/-- The inverse of `condensedSectionOfAdicSection`: a global section of the pullback of the module
object of `H` as a global section of the pullback of `H`. -/
def adicSectionOfCondensedSection (x : S ⟶ T) (H : AdicSheaf ℓ T)
    (s : 𝟙ₘ ⟶ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
      ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    AdicSheaf.unit ℓ S ⟶ (x)^*ᵃ[ℓ].obj H :=
  (adicSheafEquivCondensedMod ℓ S).fullyFaithfulFunctor.preimage
    ((adicSheafEquivCondensedModTensorUnitIso ℓ S).hom ≫ s ≫
      (adicUpperStarCompCondensedModIso ℓ x).inv.app H)

theorem condensedSectionOfAdicSection_adicSectionOfCondensedSection (x : S ⟶ T)
    (H : AdicSheaf ℓ T)
    (s : 𝟙ₘ ⟶ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
      ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    condensedSectionOfAdicSection x H (adicSectionOfCondensedSection x H s) = s := by
  rw [condensedSectionOfAdicSection, adicSectionOfCondensedSection, Functor.FullyFaithful.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_assoc]
  exact Category.comp_id _

theorem adicSectionOfCondensedSection_condensedSectionOfAdicSection (x : S ⟶ T)
    (H : AdicSheaf ℓ T) (β : AdicSheaf.unit ℓ S ⟶ (x)^*ᵃ[ℓ].obj H) :
    adicSectionOfCondensedSection x H (condensedSectionOfAdicSection x H β) = β := by
  apply (adicSheafEquivCondensedMod ℓ S).fullyFaithfulFunctor.map_injective
  rw [adicSectionOfCondensedSection, Functor.FullyFaithful.map_preimage,
    condensedSectionOfAdicSection]
  simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_assoc]
  exact Category.comp_id _

theorem bijective_adicSectionOfCondensedSection (x : S ⟶ T) (H : AdicSheaf ℓ T) :
    Function.Bijective (adicSectionOfCondensedSection x H) :=
  Function.bijective_iff_has_inverse.2 ⟨condensedSectionOfAdicSection x H,
    condensedSectionOfAdicSection_adicSectionOfCondensedSection x H,
    adicSectionOfCondensedSection_condensedSectionOfAdicSection x H⟩

/-- `adicSectionOfCondensedSection` carries the pullback of global sections of module objects to
the pullback of global sections of `ℓ`-adic sheaves. -/
theorem adicSectionOfCondensedSection_upperStarSectionMap (σ : S ⟶ S) (x : S ⟶ T)
    (h : σ ≫ x = x) (H : AdicSheaf ℓ T)
    (s : 𝟙ₘ ⟶ (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
      ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    adicSectionOfCondensedSection x H
        (upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ h
          ((adicSheafEquivCondensedMod ℓ T).functor.obj H) s) =
      adicUpperStarSectionMap σ x h H (adicSectionOfCondensedSection x H s) := by
  have e := condensedSectionOfAdicSection_adicUpperStarSectionMap σ x h H
    (adicSectionOfCondensedSection x H s)
  rw [condensedSectionOfAdicSection_adicSectionOfCondensedSection] at e
  rw [← e, adicSectionOfCondensedSection_condensedSectionOfAdicSection]

end Adic

section Field

/-! ### Sections over the separable closure and the stalk at the geometric point -/

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

-- `Spec Ω̄` formed from the commutative ring underlying the field `Ω̄ = AlgebraicClosure Ω`, as in
-- statements about an arbitrary separably closed field.
local notation "Ω̄ₐ" => Spec (@CommRingCat.of (AlgebraicClosure Ω) Field.toCommRing)

omit [IsSepClosure K Ω] in
/-- The geometric point `fieldGeometricPoint K Ω`, with `Spec Ω̄` formed from the commutative ring
underlying the field `Ω̄`, as in statements about an arbitrary separably closed field. The two
forms of `Spec Ω̄` are definitionally equal; the module-level constructions below use this one, so
that they match those statements syntactically. -/
def fieldGeometricPoint' : Ω̄ₐ ⟶ Spec (.of K) :=
  fieldGeometricPoint K Ω

omit [IsSepClosure K Ω] in
/-- The geometric point `Spec Ω̄ ⟶ Spec K` factors through `Spec Ω`. -/
theorem specFieldMap_comp_specFieldMap :
    specFieldMap Ω (AlgebraicClosure Ω) ≫ specFieldMap K Ω = fieldGeometricPoint' K Ω := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
  rw [← Spec.map_comp, Category.comp_id]
  congr 2

variable {K Ω}

/-- The automorphism `(fieldGaloisSpecIso σ).hom` of `Spec Ω̄`, with `Spec Ω̄` formed as for
`fieldGeometricPoint'`. -/
def fieldGaloisSpecHom' (σ : Gal(Ω/K)) : Ω̄ₐ ⟶ Ω̄ₐ :=
  (fieldGaloisSpecIso σ).hom

/-- `fieldGaloisSpecHom' σ` lies over the geometric point (`fieldGaloisSpecIso_over`). -/
theorem fieldGaloisSpecHom'_over (σ : Gal(Ω/K)) :
    fieldGaloisSpecHom' σ ≫ fieldGeometricPoint' K Ω = fieldGeometricPoint' K Ω :=
  fieldGaloisSpecIso_over σ

/-- The extension `σ̄` of `σ` to the algebraic closure lies over `σ`. -/
theorem specFieldMap_comp_specMap_galois (σ : Gal(Ω/K)) :
    specFieldMap Ω (AlgebraicClosure Ω) ≫ Spec.map (CommRingCat.ofHom (σ).toRingHom) =
      fieldGaloisSpecHom' σ ≫ specFieldMap Ω (AlgebraicClosure Ω) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  ext x
  have hσ : algebraicClosureRestriction K Ω (fieldGaloisLift K Ω σ) = σ :=
    (MulEquiv.ofBijective _ (algebraicClosureRestriction_bijective K Ω)).apply_symm_apply σ
  have hx := AlgEquiv.restrictNormal_commutes (fieldGaloisLift K Ω σ) Ω x
  change algebraMap Ω (AlgebraicClosure Ω)
    (algebraicClosureRestriction K Ω (fieldGaloisLift K Ω σ) x) = _ at hx
  rw [hσ] at hx
  exact hx

variable (K Ω)

local notation "x̄" => fieldGeometricPoint' K Ω

/-- The global section of the pullback of the module object of `G` attached to
`u : Lπ^*(Λ[-n]) ⟶ Lq^* C` on `Spec Ω`: transport `u` to `Spec Ω̄`, take `Hⁿ`
(`sepClosedSectionsHomology`) and compose with `φ`. -/
def fieldSectionsCondensedSection (C : DΛ[Λℓ, Spec (.of K)]) (G : LisseSheaf ℓ (Spec (.of K)))
    (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    𝟙ₘ ⟶ (x̄)^*⟦Λℓ⟧.obj ((adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) :=
  sepClosedSectionsHomology ℓ x̄ n C
      (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
        (specFieldMap_comp_specFieldMap K Ω) n u) ≫
    (x̄)^*⟦Λℓ⟧.map φ.hom

/-- `fieldSectionsCondensedSection` is bijective. -/
theorem bijective_fieldSectionsCondensedSection (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) :
    Function.Bijective (fieldSectionsCondensedSection ℓ K Ω C G n φ) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact (bijective_comp_iso_hom ((x̄)^*⟦Λℓ⟧.mapIso φ)).comp
    ((bijective_sepClosedSectionsHomology ℓ x̄ n C).comp
      (bijective_schemeSectionsTransport_algebraicClosure Λℓ Ω
        (specFieldMap_comp_specFieldMap K Ω) n C))

/-- `fieldSectionsCondensedSection` carries the canonical action of `Spec σ` on `Spec Ω` over
`Spec K` to the pullback of global sections along the extension of `σ` to `Spec Ω̄`. -/
theorem fieldSectionsCondensedSection_transport (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (σ : Gal(Ω/K))
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsCondensedSection ℓ K Ω C G n φ
        (schemeSectionsTransport Λℓ (Spec.map (CommRingCat.ofHom (σ).toRingHom))
          (specMap_algEquiv_comp_specFieldMap σ) n u) =
      upperStarSectionMap Λℓ (fieldGaloisSpecHom' σ) (fieldGaloisSpecHom'_over σ)
        ((adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
        (fieldSectionsCondensedSection ℓ K Ω C G n φ u) := by
  have e₁ := schemeSectionsTransport_comm Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
    (specFieldMap_comp_specMap_galois σ) (specFieldMap_comp_specFieldMap K Ω)
    (specMap_algEquiv_comp_specFieldMap σ) (fieldGaloisSpecHom'_over σ) n u
  have e₂ := sepClosedSectionsHomology_transport ℓ x̄ n C (fieldGaloisSpecHom' σ)
    (fieldGaloisSpecHom'_over σ)
    (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
      (specFieldMap_comp_specFieldMap K Ω) n u)
  have e₃ := upperStarSectionMap_comp_map Λℓ (fieldGaloisSpecHom' σ)
    (fieldGaloisSpecHom'_over σ) φ.hom
    (sepClosedSectionsHomology ℓ x̄ n C
      (schemeSectionsTransport Λℓ (specFieldMap Ω (AlgebraicClosure Ω))
        (specFieldMap_comp_specFieldMap K Ω) n u))
  unfold fieldSectionsCondensedSection
  rw [e₁, e₂]
  exact e₃

/-- The identification of morphisms `u : Lπ^*(Λ[-n]) ⟶ Lq^* C` on `Spec Ω` with the stalk of `G`
at the geometric point: read the global section `fieldSectionsCondensedSection` of the module
object as a global section of the pullback of `G`. -/
def fieldSectionsMonodromyHom (C : DΛ[Λℓ, Spec (.of K)]) (G : LisseSheaf ℓ (Spec (.of K)))
    (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj)
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    (adicGlobalSectionsModule ℓ (Spec (.of (AlgebraicClosure Ω)))).obj
      ((fieldGeometricPoint K Ω)^*ᵃ[ℓ].obj G.obj) :=
  adicGlobalSectionOfHom (adicSectionOfCondensedSection x̄ G.obj
    (fieldSectionsCondensedSection ℓ K Ω C G n φ u))

/-- `fieldSectionsMonodromyHom` is bijective. -/
theorem bijective_fieldSectionsMonodromyHom (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) :
    Function.Bijective (fieldSectionsMonodromyHom ℓ K Ω C G n φ) :=
  (bijective_globalSectionOfModHom _).comp
    ((bijective_adicSectionOfCondensedSection x̄ G.obj).comp
      (bijective_fieldSectionsCondensedSection ℓ K Ω C G n φ))

/-- **Equivariance.** `fieldSectionsMonodromyHom` carries the canonical action of `Spec σ` on
`Spec Ω` over `Spec K` to the Galois action of the extension of `σ` on the global sections of the
pullback of `G` to `Spec Ω̄`. -/
theorem fieldSectionsMonodromyHom_galoisGlobalSections (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (σ : Gal(Ω/K))
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsMonodromyHom ℓ K Ω C G n φ
        (schemeSectionsTransport Λℓ (Spec.map (CommRingCat.ofHom (σ).toRingHom))
          (specMap_algEquiv_comp_specFieldMap σ) n u) =
      ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections (fieldGaloisSpecIso σ).hom
        (fieldGeometricPoint K Ω) (fieldGaloisSpecIso_over σ) G.obj)).hom
        (fieldSectionsMonodromyHom ℓ K Ω C G n φ u) := by
  have e₄ := adicSectionOfCondensedSection_upperStarSectionMap (fieldGaloisSpecHom' σ) x̄
    (fieldGaloisSpecHom'_over σ) G.obj (fieldSectionsCondensedSection ℓ K Ω C G n φ u)
  have e₅ := galoisGlobalSections_globalSectionOfModHom (fieldGaloisSpecIso σ).hom
    (fieldGeometricPoint K Ω) (fieldGaloisSpecIso_over σ) G.obj
    (adicSectionOfCondensedSection x̄ G.obj (fieldSectionsCondensedSection ℓ K Ω C G n φ u))
  unfold fieldSectionsMonodromyHom
  rw [fieldSectionsCondensedSection_transport, e₄]
  exact e₅.symm

/-- **Equivariance with field monodromy.** `fieldSectionsMonodromyHom` carries the canonical
action of `Spec σ` to the monodromy action of `σ ∈ Gal(Ω/K)` on the stalk of `G`. -/
theorem fieldSectionsMonodromyHom_fieldMonodromy (C : DΛ[Λℓ, Spec (.of K)])
    (G : LisseSheaf ℓ (Spec (.of K))) (n : ℤ)
    (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
      (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj) (σ : Gal(Ω/K))
    (u : schemeSectionsUnit Λℓ (Spec (.of Ω)) n ⟶ L((specFieldMap K Ω)^*⟦Λℓ⟧).obj C) :
    fieldSectionsMonodromyHom ℓ K Ω C G n φ
        (schemeSectionsTransport Λℓ (Spec.map (CommRingCat.ofHom (σ).toRingHom))
          (specMap_algEquiv_comp_specFieldMap σ) n u) =
      fieldMonodromy ℓ K Ω G σ (fieldSectionsMonodromyHom ℓ K Ω C G n φ u) := by
  rw [fieldMonodromy_eq_galoisGlobalSections]
  exact fieldSectionsMonodromyHom_galoisGlobalSections ℓ K Ω C G n φ σ u

end Field

end Langlands.Henniart.Laumon
