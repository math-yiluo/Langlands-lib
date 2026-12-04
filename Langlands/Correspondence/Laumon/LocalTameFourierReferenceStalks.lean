import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections
import Langlands.Correspondence.Laumon.StrictlyHenselianDerivedSections
import Langlands.Correspondence.Laumon.TraitGenericFibreTameAction

/-!
# Ranks and wild actions of the local Fourier reference stalks

The equivariant comparison for the identity trait carries the generic-fibre computation
to the nearby stalk. Trivialization over the tame closure makes the generic-fibre line
finite of rank one with trivial wild inertia.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ
local notation "ΓΛ[" ℓ "]" => MonObj.Γ (Λ[ℓ])

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The module of the reference stalk is a line with trivial wild inertia action. -/
def IsTameLineStalk {M : ModuleCat.{u + 1} ΓΛ[ℓ]}
    (ρ : Gal(endGenericClosure k/endField k) → (M ⟶ M)) : Prop :=
  Module.Finite ΓΛ[ℓ] M ∧ Module.finrank ΓΛ[ℓ] M = 1 ∧ ∀ σ ∈ endWildInertia k, ρ σ = 𝟙 M

/-- The reference stalks of the constant and Kummer formulas are finite tame lines. -/
def LocalTameFourierReferenceStalksStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    IsTameLineStalk ℓ (endGenericStalkAction k ℓ .dualInfinity
      (lisseComplex ℓ (puncturedEnd k .dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj) ∧
    IsTameLineStalk ℓ (endGenericStalkAction k ℓ .dualZero
      (ProEtale.tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1))) ∧
    ∀ (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
      (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), χ ≠ 1 →
      IsTameLineStalk ℓ (endGenericStalkAction k ℓ .dualInfinity
        (endKummerGaussComplex k ℓ n hζ₀ .dualInfinity χ χ ψ)) ∧
      IsTameLineStalk ℓ (endGenericStalkAction k ℓ .dualZero
        (endKummerGaussComplex k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ))

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

local notation "DΛ[" X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj (Λ[ℓ]) X))
local notation "X" => traitNearbyGeneric (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "Ω" => endGenericClosure k

private theorem finite_finrank_of_linearEquiv_self {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) :
    Module.Finite R M ∧ Module.finrank R M = 1 :=
  ⟨(Module.Finite.equiv_iff e).2 inferInstance, e.finrank_eq.trans (Module.finrank_self R)⟩

section Point

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- On a separably closed point, the degree-zero derived coefficient sections of the regular
module placed in degree zero are free of rank one over `Γ(Λ)`. -/
private def regularDerivedSectionsLinearEquiv {F : Type u} [CommRing F] (hF : IsField F)
    (hsep : letI := hF.toField; IsSepClosed F) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).obj
      ((condensedRingCoefficientSections Λ (Spec (.of F))).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (Mod.regular (condensedRingObj Λ (Spec (.of F))))))) ≃ₗ[MonObj.Γ Λ] MonObj.Γ Λ :=
  (((pointCoefficientSectionsHomologyIso Λ hF hsep 0).app _).symm ≪≫
    (condensedRingCoefficientSections Λ (Spec (.of F))).mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)).toLinearEquiv.trans
    (regularCoefficientSectionsLinearEquiv Λ hF hsep).symm

/-- A module isomorphic to the degree-zero derived sections of the regular module on a
separably closed point is finite of rank one. -/
private theorem finite_finrank_of_iso_regularDerivedSections [Nontrivial (MonObj.Γ Λ)]
    {F : Type u} [CommRing F] (hF : IsField F) (hsep : letI := hF.toField; IsSepClosed F)
    {M : ModuleCat.{u + 1} (MonObj.Γ Λ)}
    (e : M ≅ (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).obj
      ((condensedRingCoefficientSections Λ (Spec (.of F))).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (Mod.regular (condensedRingObj Λ (Spec (.of F))))))) :
    Module.Finite (MonObj.Γ Λ) M ∧ Module.finrank (MonObj.Γ Λ) M = 1 :=
  finite_finrank_of_linearEquiv_self
    (e.toLinearEquiv.trans (regularDerivedSectionsLinearEquiv Λ hF hsep))

end Point

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
set_option maxHeartbeats 400000 in
private theorem finite_finrank_traitGenericFibreCohomology_of_tameUnit
    (e : FourierEnd) (D : DΛ[puncturedEnd k e])
    (hD : (L((tameEndPoint k e)^*⟦Λ[ℓ]⟧)).obj D ≅ 𝟙_ _) :
    Module.Finite ΓΛ[ℓ] ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} ΓΛ[ℓ]) 0).obj
        (traitGenericFibreComplex Λ[ℓ] D)) ∧
      Module.finrank ΓΛ[ℓ] ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} ΓΛ[ℓ]) 0).obj
        (traitGenericFibreComplex Λ[ℓ] D)) = 1 := by
  let j := traitGeometricGenericPoint k
  let q := traitGenericToTame k
  let a := (finiteFourierTargetGenericFibreIso k).hom
  let P := (L((j)^*⟦Λ[ℓ]⟧)).obj D
  let ΓX := (condensedRingCoefficientSections Λ[ℓ] X).rightDerivedFunctor
  let ΓΩ := condensedRingCoefficientSections Λ[ℓ] (Spec (.of Ω))
  let eU : P ≅ 𝟙_ _ :=
    (leftDerivedUpperStarCompOfEq Λ[ℓ] (traitGenericToTame_comp k e)).app D ≪≫
      (L((q)^*⟦Λ[ℓ]⟧)).mapIso hD ≪≫ leftDerivedUpperStarUnitIso Λ[ℓ] q
  let eΓ : traitGenericFibreComplex Λ[ℓ] D ≅ ΓΩ.rightDerivedFunctor.obj (𝟙_ _) :=
    (rightDerivedLowerStarCompCoefficientSectionsIso Λ[ℓ] (toSpecZ X)).app P ≪≫
      ΓX.mapIso eU ≪≫ ΓX.mapIso (leftDerivedUpperStarUnitIso Λ[ℓ] a).symm ≪≫
      derivedCoefficientSectionsUpperStarIsoOfIsIso Λ[ℓ] a _
  have := nontrivial_Γ_padicAlgClRingObj.{u} ℓ
  exact finite_finrank_of_iso_regularDerivedSections Λ[ℓ] (F := Ω) (Field.toIsField _)
    (IsField.isSepClosed_toField (hs := IsSepClosure.sep_closed (endField k)))
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} ΓΛ[ℓ]) 0).mapIso
      (eΓ ≪≫ ΓΩ.rightDerivedFunctor.mapIso (DerivedCategory.singleFunctorObjUnitIso
        (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of Ω))) Ab.{u + 1})
          (condensedRingObj Λ[ℓ] (Spec (.of Ω))))).symm))

omit [Fact (ringChar k ≠ ℓ)] in
set_option maxHeartbeats 400000 in
/-- The identity-trait comparison makes any complex trivialized over the tame closure
into a finite tame line on the degree-zero generic stalk. -/
theorem isTameLineStalk_of_tameUnit
    (e : FourierEnd) (D : DΛ[puncturedEnd k e])
    (hC : IsTraitGenericFibreComparison Λ[ℓ] D)
    (hD : (L((tameEndPoint k e)^*⟦Λ[ℓ]⟧)).obj D ≅ 𝟙_ _) :
    IsTameLineStalk ℓ (endGenericStalkAction k ℓ e D) := by
  obtain ⟨hf, hr⟩ := finite_finrank_traitGenericFibreCohomology_of_tameUnit ℓ e D hD
  have : IsIso (traitGenericFibreComparison Λ[ℓ] D) := hC.1
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} ΓΛ[ℓ]) 0
  let cmp := H.mapIso (asIso (traitGenericFibreComparison Λ[ℓ] D))
  refine ⟨(Module.Finite.equiv_iff cmp.toLinearEquiv).1 hf, cmp.toLinearEquiv.finrank_eq.symm.trans hr, ?_⟩
  intro σ hσ
  have h := H.congr_map (hC.2 σ)
  rw [traitGenericFibreAction_eq_id_of_tameUnit k Λ[ℓ] e D hD hσ, Category.id_comp,
    H.map_comp] at h
  have h' : cmp.hom ≫ endGenericStalkAction k ℓ e D σ = cmp.hom ≫ 𝟙 _ :=
    h.symm.trans (Category.comp_id _).symm
  exact (cancel_epi cmp.hom).mp h'

set_option maxHeartbeats 600000 in
private theorem boundedConstructible_endKummerGaussComplex (n : ℕ) [NeZero n] {ζ₀ : k}
    (hζ₀ : IsPrimitiveRoot ζ₀ n) (e : FourierEnd)
    (χ χ' : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)) :
    boundedConstructible (condensedRingObj Λ[ℓ] (puncturedEnd k e))
      (endKummerGaussComplex k ℓ n hζ₀ e χ χ' ψ) := by
  let f := endUniformizerToGm k e
  let b := gmStructure k
  let B := boundedConstructibleKummerLine k ℓ n hζ₀ χ
  let G := gaussLine k ℓ n hζ₀ χ' ψ
  let P := (L((b)^*⟦Λ[ℓ]⟧)).obj G
  have hG := (boundedConstructible _).prop_of_iso (boundedConstructibleGaussLineObjIso k ℓ n hζ₀ χ' ψ)
    (boundedConstructibleGaussLine k ℓ n hζ₀ χ' ψ).property
  have hP : boundedConstructible (condensedRingObj Λ[ℓ] (fourierPuncturedLine k).left) P :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ[ℓ] b G hG
  have hBP : boundedConstructible (condensedRingObj Λ[ℓ] (fourierPuncturedLine k).left)
      (B.obj ⊗ P) :=
    ObjectProperty.prop_tensor B.property hP
  let Q := adicSheafEquivCondensedMod ℓ (gmOpen k)
  let V := kummerLisseSheaf k ℓ n hζ₀ χ
  have eK : (L((f)^*⟦Λ[ℓ]⟧)).obj B.obj ≅
      (lisseComplex ℓ (puncturedEnd k e) (endKummerSheaf k ℓ n hζ₀ e χ)).obj :=
    (leftDerivedUpperStarIsoMapDerivedCategory Λ[ℓ] f).app B.obj ≪≫
      (((f)^*⟦Λ[ℓ]⟧).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso
        (((f)^*⟦Λ[ℓ]⟧).mapIso (Q.counitIso.app (kummerLine k ℓ n hζ₀ χ)).symm ≪≫
          ((adicUpperStarCompCondensedModIso ℓ f).app V.obj).symm)
  have hb : f ≫ b = puncturedEndToBase k e := gmSpecHom_comp_gmStructure _ _
  let eG := ((leftDerivedUpperStarCompOfEq Λ[ℓ] hb).app G).symm
  have E : (L((f)^*⟦Λ[ℓ]⟧)).obj (B.obj ⊗ P) ≅ endKummerGaussComplex k ℓ n hζ₀ e χ χ' ψ :=
    (Functor.Monoidal.μIso (L((f)^*⟦Λ[ℓ]⟧)) _ _).symm ≪≫ (eK ⊗ᵢ eG)
  exact (boundedConstructible _).prop_of_iso E
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ[ℓ] f _ hBP)

/-- The equivariant comparison for the identity trait implies the tame line property
of each reference stalk. -/
def LocalTameFourierReferenceStalkReductionStatement : Prop :=
  TraitSpecializationTriangleStatement.{u} → LocalTameFourierReferenceStalksStatement.{u}

set_option maxHeartbeats 600000 in
/-- Apply the tame-field trivializations in the identity-trait comparison. -/
theorem localTameFourierReferenceStalks :
    LocalTameFourierReferenceStalkReductionStatement.{u} := by
  intro hTrait k _ _ ℓ _ _ ψ hψ
  obtain ⟨_, _, hCompare, _⟩ := hTrait k ℓ
  let U := lisseComplex ℓ (puncturedEnd k .dualInfinity) (LisseSheaf.unit ℓ)
  have : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  have hTate : boundedConstructible (condensedRingObj Λ[ℓ] (puncturedEnd k .dualZero))
      (tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1)) :=
    boundedConstructible_singleFunctor_zero_obj Λ[ℓ] _
      (isLocallyFree_tateTwist ℓ (puncturedEndToBase k .dualZero) (-1)).isConstructibleModuleObject
  refine ⟨isTameLineStalk_of_tameUnit ℓ .dualInfinity U.obj (hCompare _ U.property)
    (tameEndPullbackConstantIso k ℓ .dualInfinity),
    isTameLineStalk_of_tameUnit ℓ .dualZero _ (hCompare _ hTate)
      (tameEndPullbackTateTwistIso k ℓ .dualZero (-1)), ?_⟩
  intro n _ ζ₀ hζ₀ χ hχ
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  obtain ⟨e₀⟩ := nonempty_tameEndPullbackKummerGaussIso k ℓ n hζ₀ .dualInfinity χ χ ψ hχ hψ
  obtain ⟨e₁⟩ := nonempty_tameEndPullbackKummerGaussIso k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ hχ' hψ
  exact ⟨isTameLineStalk_of_tameUnit ℓ .dualInfinity _
    (hCompare _ (boundedConstructible_endKummerGaussComplex ℓ n hζ₀ .dualInfinity χ χ ψ)) e₀,
    isTameLineStalk_of_tameUnit ℓ .dualZero _
      (hCompare _ (boundedConstructible_endKummerGaussComplex ℓ n hζ₀ .dualZero χ χ⁻¹ ψ)) e₁⟩

end Langlands.Henniart.Laumon
