import WeilConjectures.SixFunctors.ProEtale.Adic.LisseOverField
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerShriek
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FinitelyPresentedStalk
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseExtensionByZeroSpecializes

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

variable {l : ℕ} [Fact l.Prime]

local notation "𝐐" => Profinite.padicAlgClRingObj l
local notation "Λ[" X "]" => condensedRingObj (Profinite.padicAlgClRingObj l) X

/-- The `ℓ`-adic sheaf of a locally free module object over the condensed coefficient ring
is lisse. -/
theorem isAdicLisseSheaf_inverse_obj_of_isLocallyFree {X : Scheme.{u}}
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) Λ[X]}
    (hM : IsLocallyFree Λ[X] M) :
    IsAdicLisseSheaf ((adicSheafEquivCondensedMod l X).inverse.obj M) := by
  obtain ⟨𝒰, h𝒰⟩ := (isLocallyFree_iff M).1 hM
  refine IsAdicLisseSheaf.of_presieve (Presieve.ofArrows 𝒰.X 𝒰.f) 𝒰.mem₀ ?_
  rintro V f ⟨i⟩
  obtain ⟨n, ⟨e⟩⟩ := h𝒰 i
  exact (isAdicLisseSheaf_inverse_obj_finiteFree (𝒰.X i) n).of_iso
    ((adicSheafEquivCondensedMod l (𝒰.X i)).inverse.mapIso
        (e.symm ≪≫ (CondensedRing.upperStar 𝐐 (𝒰.f i)).mapIso
          ((adicSheafEquivCondensedMod l X).counitIso.app M).symm ≪≫
          ((adicUpperStarCompCondensedModIso l (𝒰.f i)).app _).symm) ≪≫
      ((adicSheafEquivCondensedMod l (𝒰.X i)).unitIso.app _).symm)

/-- A map from the regular module to the extension by zero of a locally free module
vanishes when every point of the open generizes to a point specializing outside the open. -/
theorem eq_zero_of_regular_hom_openImmersionLowerShriek {U Z : Scheme.{u}} (i : U ⟶ Z)
    [IsOpenImmersion i]
    {N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) Λ[U]}
    (hN : IsLocallyFree Λ[U] N)
    (hU : ∀ y : U, ∃ y' : U, y' ⤳ y ∧ ∃ x : Z, x ∉ Set.range i ∧ i y' ⤳ x)
    (β : CategoryTheory.Mod.regular Λ[Z] ⟶
      (CondensedRing.openImmersionLowerShriek 𝐐 i).obj N) :
    β = 0 := by
  let EZ := adicSheafEquivCondensedMod l Z
  let EU := adicSheafEquivCondensedMod l U
  let H := EU.inverse.obj N
  have hH : IsAdicLisseSheaf H := isAdicLisseSheaf_inverse_obj_of_isLocallyFree hN
  let e : (CondensedRing.openImmersionLowerShriek 𝐐 i).obj N ≅
      EZ.functor.obj ((i)_!ᵃ[l].obj ((𝟙 U)_*ᵃ[l].obj H)) :=
    (CondensedRing.openImmersionLowerShriek 𝐐 i).mapIso
        (EU.counitIso.app N).symm ≪≫
      ((adicOpenImmersionLowerShriekCompCondensedModIso l Z i).app H).symm ≪≫
      EZ.functor.mapIso ((i)_!ᵃ[l].mapIso ((adicLowerStarId l U).app H).symm)
  let γ : EZ.functor.obj (AdicSheaf.unit l Z) ⟶
      EZ.functor.obj ((i)_!ᵃ[l].obj ((𝟙 U)_*ᵃ[l].obj H)) :=
    (adicSheafEquivCondensedModUnitIso l Z).hom ≫ β ≫ e.hom
  have hγ : EZ.functor.preimage γ = 0 :=
    eq_zero_of_forall_specializes_notMem_range i (𝟙 U) hH _ (by simpa using hU)
  have h0 : γ = 0 := by
    rw [← EZ.functor.map_preimage γ, hγ, Functor.map_zero]
  have h1 : β ≫ e.hom = 0 := by
    rw [← cancel_epi (adicSheafEquivCondensedModUnitIso l Z).hom, comp_zero]
    exact h0
  rw [← cancel_mono e.hom, zero_comp]
  exact h1

namespace CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- A map from the regular module in degree zero to the derived pushforward of a module in
degree zero vanishes when the module has no nonzero map from the regular module. -/
theorem eq_zero_of_single_regular_hom_rightDerivedLowerStar {Z S : Scheme.{u}} (g : Z ⟶ S)
    (P : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z))
    (hP : ∀ β : CategoryTheory.Mod.regular (condensedRingObj Λ Z) ⟶ P, β = 0)
    (φ : (DerivedCategory.singleFunctor _ 0).obj
        (CategoryTheory.Mod.regular (condensedRingObj Λ S)) ⟶
      (lowerStar Λ g).rightDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj P)) :
    φ = 0 := by
  let adj := derivedUpperStarLowerStarAdjunction Λ g
  let e : (upperStar Λ g).leftDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj
        (CategoryTheory.Mod.regular (condensedRingObj Λ S))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (CategoryTheory.Mod.regular (condensedRingObj Λ Z)) :=
    (leftDerivedUpperStarIsoMapDerivedCategory Λ g).app _ ≪≫
      ((upperStar Λ g).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (upperStarObjRegularIso Λ g)
  let ψ := e.inv ≫ (adj.homEquiv _ _).symm φ
  have hψ : ψ = 0 := by
    rw [← (DerivedCategory.singleFunctor _ 0).map_preimage ψ,
      hP ((DerivedCategory.singleFunctor _ 0).preimage ψ), Functor.map_zero]
  have h : (adj.homEquiv _ _).symm φ = 0 := by
    rw [← cancel_epi e.inv, comp_zero]
    exact hψ
  rw [← (adj.homEquiv _ _).apply_symm_apply φ, h, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

end CondensedRing

/-- Degree-zero compact cohomology of a locally free module vanishes: a map from the regular
module in degree zero to the compact pushforward of a locally free module in degree zero is
zero, when every point of the source generizes to a point specializing outside the source in
the compactification. -/
theorem eq_zero_of_single_regular_hom_rightDerivedLowerShriek {U S : Scheme.{u}} {f : U ⟶ S}
    (c : Compactification f)
    {N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) Λ[U]}
    (hN : IsLocallyFree Λ[U] N)
    (hU : ∀ y : U, ∃ y' : U, y' ⤳ y ∧ ∃ x : c.Z, x ∉ Set.range c.i ∧ c.i y' ⤳ x)
    (φ : (DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular Λ[S]) ⟶
      (CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐 c).obj
        ((DerivedCategory.singleFunctor _ 0).obj N)) :
    φ = 0 := by
  let e := ((CondensedRing.openImmersionLowerShriek 𝐐 c.i).mapDerivedCategorySingleFunctor 0).app N
  have h := CondensedRing.eq_zero_of_single_regular_hom_rightDerivedLowerStar 𝐐 c.g
    ((CondensedRing.openImmersionLowerShriek 𝐐 c.i).obj N)
    (eq_zero_of_regular_hom_openImmersionLowerShriek c.i hN hU)
    (φ ≫ (CondensedRing.lowerStar 𝐐 c.g).rightDerivedFunctor.map e.hom)
  rw [← cancel_mono ((CondensedRing.lowerStar 𝐐 c.g).rightDerivedFunctor.map e.hom), zero_comp]
  exact h

end AlgebraicGeometry.ProEtale
