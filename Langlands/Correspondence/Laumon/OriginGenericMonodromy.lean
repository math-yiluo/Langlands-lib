import Langlands.Correspondence.Laumon.TraitGenericFibreSections
import Langlands.Correspondence.Laumon.FiniteTargetOriginGenericSections
import Langlands.Correspondence.Laumon.FieldSectionsMonodromyNaturality
import Langlands.Correspondence.Laumon.FieldSectionsMonodromyLinear
import Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromy
import Langlands.Correspondence.Laumon.LocalFourierRankSwan

/-!
# The geometric generic fibre of the origin trait and the monodromy of a lisse sheaf

Let `C` be a complex on the arithmetic generic point `η = Spec K` of the origin trait, `G` a lisse
sheaf on `η`, and `φ : Hⁿ(C) ≅ G` an identification of condensed models. Degree `n` of the
geometric generic fibre `RΓ(η̄, C)` of the identity chart is identified with the monodromy
representation of `Gal(Ω/K)` on the stalk of `G` (`originGenericMonodromyEquiv`), by a
`ℚ̄_ℓ`-linear isomorphism carrying the monodromy action to the Galois action
`traitGenericFibreAction` (`isLocalFourierStalkIdentification_originGenericMonodromyEquiv`).
The identification is natural: for morphisms `c : C ⟶ C'` and `f : G ⟶ G'` with
`φ ≫ f = Hⁿ(c) ≫ φ'`, it carries the stalk map of `f` to the map induced by `c`
(`originGenericMonodromyEquiv_naturality`).

Both sides are parametrized by the morphisms `Lπ^*(Λ[-n]) ⟶ Lp^* C` on the geometric generic
fibre: the cohomology by `schemeSectionsHomEquiv`, the stalk by the transport to `Spec Ω` along
the comparison `finiteFourierTargetGenericFibreIso` followed by `fieldSectionsMonodromyHom`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

/- The instance choices below make the terms elaborated in this file use the same instances
as the types of the derived pullback, pushforward and section functors that they are compared
with. -/
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid
attribute [local instance 200000] CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology
  CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures
  CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
attribute [local instance 300000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

namespace Langlands.Henniart.Laumon

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section GenericFibre

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

set_option hygiene false in
local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
set_option hygiene false in
local notation "η₀" => puncturedEnd k FourierEnd.zero
set_option hygiene false in
local notation "X" => traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))
set_option hygiene false in
local notation "π" =>
  toSpecZ (traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero)))
set_option hygiene false in
local notation "P" => L((traitGeometricGenericPoint k)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
set_option hygiene false in
local notation "H" =>
  DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ (Profinite.padicAlgClRingObj ℓ)))
set_option hygiene false in
local notation "γ[" σ "]" => traitNearbyGenericGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)
set_option hygiene false in
local notation "d₀" => finiteFourierTargetGenericFibreIso k

variable (k) in
/-- Under the comparison with `Spec Ω`, the geometric generic fibre of the identity chart lies
over the arithmetic generic point through `Spec Ω ⟶ Spec K`. -/
theorem finiteFourierTargetGenericFibreIso_inv_comp_geometricGenericPoint :
    (d₀).inv ≫ traitGeometricGenericPoint k = specFieldMap (endField k) (endGenericClosure k) := by
  change (d₀).inv ≫ (d₀).hom ≫ specFieldMap (endField k) (endGenericClosure k) = _
  rw [Iso.inv_hom_id_assoc]

section Parametrization

variable (C : DΛ[Λℓ, η₀]) (G : LocalFourierEndLisse k ℓ .zero) (n : ℤ)
  (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
    (adicSheafEquivCondensedMod ℓ η₀).functor.obj G.obj)

/-- The morphisms `Lπ^*(Λ[-n]) ⟶ Lp^* C` on the geometric generic fibre of the identity chart. -/
abbrev OriginGenericSections : Type (u + 1) :=
  schemeSectionsUnit Λℓ X n ⟶ (P).obj C

/-- The multiplication by `c ∈ ℚ̄_ℓ` on `OriginGenericSections`: precomposition with the
multiplication by `c` on `Lπ^*(Λ[-n])`. -/
def originGenericSmul (c : PadicAlgCl ℓ) (w : OriginGenericSections ℓ C n) :
    OriginGenericSections ℓ C n :=
  L((π)^*⟦Λℓ⟧).map ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
    (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) ≫ w

/-- The arithmetic action of `σ` on `OriginGenericSections`: transport along the automorphism
`γ_σ` of the geometric generic fibre. -/
def originGenericAction (σ : Gal(endGenericClosure k/endField k))
    (w : OriginGenericSections ℓ C n) : OriginGenericSections ℓ C n :=
  schemeSectionsTransport Λℓ γ[σ] (traitNearbyGenericGalois_geometricGenericPoint σ) n w

/-- From `OriginGenericSections` to degree `n` of the geometric generic fibre. -/
def originGenericCohomologyHom (w : OriginGenericSections ℓ C n) :
    (localFourierStalkScalars ℓ).obj ((H n).obj ((traitGenericFibreFunctor (k := k) Λℓ).obj C)) :=
  (schemeSectionsHomEquiv Λℓ n ((P).obj C)).symm w

/-- From `OriginGenericSections` to the stalk of `G`: transport to `Spec Ω` and apply
`fieldSectionsMonodromyHom`. -/
def originGenericMonodromyHom (w : OriginGenericSections ℓ C n) :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G :=
  fieldSectionsMonodromyHom ℓ (endField k) (endGenericClosure k) C G n φ
    (schemeSectionsTransport Λℓ (d₀).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_geometricGenericPoint k) n w)

theorem bijective_originGenericCohomologyHom :
    Function.Bijective (originGenericCohomologyHom ℓ C n) :=
  (schemeSectionsHomEquiv Λℓ n ((P).obj C)).symm.bijective

theorem bijective_originGenericMonodromyHom :
    Function.Bijective (originGenericMonodromyHom ℓ C G n φ) :=
  (bijective_fieldSectionsMonodromyHom ℓ (endField k) (endGenericClosure k) C G n φ).comp
    (bijective_schemeSectionsTransport_of_isIso Λℓ (d₀).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_geometricGenericPoint k) n C)

theorem originGenericCohomologyHom_add (w w' : OriginGenericSections ℓ C n) :
    originGenericCohomologyHom ℓ C n (w + w') =
      originGenericCohomologyHom ℓ C n w + originGenericCohomologyHom ℓ C n w' :=
  map_add (schemeSectionsHomEquiv Λℓ n ((P).obj C)).symm w w'

theorem originGenericMonodromyHom_add (w w' : OriginGenericSections ℓ C n) :
    originGenericMonodromyHom ℓ C G n φ (w + w') =
      originGenericMonodromyHom ℓ C G n φ w + originGenericMonodromyHom ℓ C G n φ w' := by
  unfold originGenericMonodromyHom
  rw [schemeSectionsTransport_add]
  exact fieldSectionsMonodromyHom_add ℓ (endField k) (endGenericClosure k) C G n φ _ _

theorem originGenericCohomologyHom_smul (c : PadicAlgCl ℓ) (w : OriginGenericSections ℓ C n) :
    originGenericCohomologyHom ℓ C n (originGenericSmul ℓ C n c w) =
      c • originGenericCohomologyHom ℓ C n w :=
  schemeSectionsHomEquiv_symm_precomp Λℓ n ((P).obj C) (Profinite.PadicAlgCl.constRingHom ℓ c) w

theorem originGenericMonodromyHom_smul (c : PadicAlgCl ℓ) (w : OriginGenericSections ℓ C n) :
    originGenericMonodromyHom ℓ C G n φ (originGenericSmul ℓ C n c w) =
      c • originGenericMonodromyHom ℓ C G n φ w :=
  (congrArg (fieldSectionsMonodromyHom ℓ (endField k) (endGenericClosure k) C G n φ)
    (schemeSectionsTransport_precomp Λℓ (d₀).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_geometricGenericPoint k) n
      ((shiftFunctor _ (-n)).map ((DerivedCategory.singleFunctor _ 0).map
        (specZScalars Λℓ (Profinite.PadicAlgCl.constRingHom ℓ c)).unop.asHom)) w)).trans
    (fieldSectionsMonodromyHom_smul ℓ (endField k) (endGenericClosure k) C G n φ c _)

theorem originGenericCohomologyHom_action (σ : Gal(endGenericClosure k/endField k))
    (w : OriginGenericSections ℓ C n) :
    originGenericCohomologyHom ℓ C n (originGenericAction ℓ C n σ w) =
      ((localFourierStalkScalars ℓ).map ((H n).map (traitGenericFibreAction (k := k) Λℓ C σ))).hom
        (originGenericCohomologyHom ℓ C n w) :=
  (AddEquiv.symm_apply_eq (schemeSectionsHomEquiv Λℓ n ((P).obj C))).2
    ((schemeSectionsHomEquiv_traitGenericFibreAction Λℓ C n σ
      ((schemeSectionsHomEquiv Λℓ n ((P).obj C)).symm w)).trans
      (congrArg (schemeSectionsTransport Λℓ γ[σ] (traitNearbyGenericGalois_geometricGenericPoint σ) n)
        (AddEquiv.apply_symm_apply (schemeSectionsHomEquiv Λℓ n ((P).obj C)) w))).symm

theorem originGenericMonodromyHom_action (σ : Gal(endGenericClosure k/endField k))
    (w : OriginGenericSections ℓ C n) :
    originGenericMonodromyHom ℓ C G n φ (originGenericAction ℓ C n σ w) =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G).representation σ
        (originGenericMonodromyHom ℓ C G n φ w) :=
  (congrArg (fieldSectionsMonodromyHom ℓ (endField k) (endGenericClosure k) C G n φ)
    (schemeSectionsTransport_comm Λℓ (d₀).inv
      (finiteFourierTargetGenericFibreIso_inv_galois k σ :
        (d₀).inv ≫ γ[σ] = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (d₀).inv)
      (finiteFourierTargetGenericFibreIso_inv_comp_geometricGenericPoint k)
      (traitNearbyGenericGalois_geometricGenericPoint σ)
      (specMap_algEquiv_comp_specFieldMap σ) n w)).trans
    (fieldSectionsMonodromyHom_fieldMonodromy ℓ (endField k) (endGenericClosure k) C G n φ σ _)

/-- The identification of the stalk of `G` with degree `n` of the geometric generic fibre. -/
def originGenericMonodromyEquiv :
    fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj ((H n).obj ((traitGenericFibreFunctor (k := k) Λℓ).obj C)) :=
  linearEquivOfBijectivePair (originGenericSmul ℓ C n)
    (bijective_originGenericMonodromyHom ℓ C G n φ) (bijective_originGenericCohomologyHom ℓ C n)
    (originGenericMonodromyHom_add ℓ C G n φ) (originGenericCohomologyHom_add ℓ C n)
    (originGenericMonodromyHom_smul ℓ C G n φ) (originGenericCohomologyHom_smul ℓ C n)

/-- **Equivariance.** The identification carries the monodromy action to the Galois action on
the geometric generic fibre. -/
theorem isLocalFourierStalkIdentification_originGenericMonodromyEquiv :
    IsLocalFourierStalkIdentification ℓ (fun σ => (H n).map (traitGenericFibreAction (k := k) Λℓ C σ))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G)
      (originGenericMonodromyEquiv ℓ C G n φ) := fun σ v =>
  linearEquivOfBijectivePair_intertwine _ _ _ _ _ _ _ (originGenericAction ℓ C n σ) _ _
    (originGenericMonodromyHom_action ℓ C G n φ σ) (originGenericCohomologyHom_action ℓ C n σ) v

end Parametrization

section Naturality

variable {C C' : DΛ[Λℓ, η₀]} (c : C ⟶ C') {G G' : LocalFourierEndLisse k ℓ .zero}
  (f : G ⟶ G') (n : ℤ)

theorem originGenericCohomologyHom_comp_map (w : OriginGenericSections ℓ C n) :
    originGenericCohomologyHom ℓ C' n (w ≫ (P).map c) =
      ((localFourierStalkScalars ℓ).map ((H n).map ((traitGenericFibreFunctor (k := k) Λℓ).map c))).hom
        (originGenericCohomologyHom ℓ C n w) :=
  (AddEquiv.symm_apply_eq (schemeSectionsHomEquiv Λℓ n ((P).obj C'))).2
    ((schemeSectionsHomEquiv_traitGenericFibreFunctor_map Λℓ c n
      ((schemeSectionsHomEquiv Λℓ n ((P).obj C)).symm w)).trans
      (congrArg (· ≫ (P).map c)
        (AddEquiv.apply_symm_apply (schemeSectionsHomEquiv Λℓ n ((P).obj C)) w))).symm

variable (φ : (DerivedCategory.homologyFunctor _ n).obj C ≅
    (adicSheafEquivCondensedMod ℓ η₀).functor.obj G.obj)
  (φ' : (DerivedCategory.homologyFunctor _ n).obj C' ≅
    (adicSheafEquivCondensedMod ℓ η₀).functor.obj G'.obj)
  (hc : φ.hom ≫ (adicSheafEquivCondensedMod ℓ η₀).functor.map f.hom =
    (DerivedCategory.homologyFunctor _ n).map c ≫ φ'.hom)

include hc in
theorem originGenericMonodromyHom_comp_map (w : OriginGenericSections ℓ C n) :
    originGenericMonodromyHom ℓ C' G' n φ' (w ≫ (P).map c) =
      lisseStalkMap ℓ (endField k) (endGenericClosure k) f
        (originGenericMonodromyHom ℓ C G n φ w) := by
  unfold originGenericMonodromyHom
  rw [schemeSectionsTransport_comp_map]
  exact fieldSectionsMonodromyHom_comp_map ℓ (endField k) (endGenericClosure k) c f n φ φ' hc.symm _

include hc in
/-- **Naturality.** The identification carries the stalk map of `f` to the map induced by `c`
on the geometric generic fibre, when `φ ≫ f = Hⁿ(c) ≫ φ'`. -/
theorem originGenericMonodromyEquiv_naturality
    (v : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G) :
    originGenericMonodromyEquiv ℓ C' G' n φ' (lisseStalkMap ℓ (endField k) (endGenericClosure k) f v) =
      ((localFourierStalkScalars ℓ).map ((H n).map ((traitGenericFibreFunctor (k := k) Λℓ).map c))).hom
        (originGenericMonodromyEquiv ℓ C G n φ v) :=
  linearEquivOfBijectivePair_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _ (· ≫ (P).map c) _ _
    (originGenericMonodromyHom_comp_map ℓ c f n φ φ' hc)
    (originGenericCohomologyHom_comp_map ℓ c n) v

end Naturality

end GenericFibre

end Langlands.Henniart.Laumon
