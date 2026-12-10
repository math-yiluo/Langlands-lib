import Langlands.Geometry.LambdaAdicWeilSheafInputs
import Langlands.Geometry.LambdaAdicIntegralLimitLisse
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree
import WeilConjectures.ZetaFunction.WeilObjectOfLisse

/-!
# The lattice step for the Weil sheaf of a lisse reduction system

This module proves `FibreLatticeStatement` (`fibreLattice`): for a lisse reduction system `L` on
`X₀`, the realization of the pulled-back system on the geometric fibre `X̄` is isomorphic, in the
bounded constructible category, to a lisse `ℓ`-adic sheaf placed in degree zero.

The integral limit of the system is locally free
(`LambdaAdicRealization.isLocallyFree_integralLimit_of_isLisseReductionSystem`). Then
`exists_isAdicLisseSheaf_iso_realize_of_isLocallyFree` applies: a locally free integral limit is
flat, so the derived extension of scalars to `ℚ̲̄_ℓ` is the plain extension of scalars in degree
zero, which is locally free and hence a lisse `ℓ`-adic sheaf with constructible module.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization
open scoped CategoryTheory.Obj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

/-- The derived categories of module objects on the pro-étale site, as in
`Langlands.Geometry.LambdaAdicRealization`. -/
noncomputable local instance (priority := 30000) adicDerivedLattice {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Reduction

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- An `ℓ`-adic sheaf whose module over `ℚ̲̄_ℓ` is locally free is lisse. -/
theorem isAdicLisseSheaf_of_isLocallyFree {X : Scheme.{u}} {F : AdicSheaf ℓ X}
    (h : IsLocallyFree (rationalRing ℓ X) ((adicSheafEquivCondensedMod ℓ X).functor.obj F)) :
    IsAdicLisseSheaf F := by
  obtain ⟨𝒰, h𝒰⟩ := (isLocallyFree_iff _).1 h
  refine ⟨Presieve.ofArrows 𝒰.X 𝒰.f, 𝒰.mem₀, fun V f hf ↦ ?_⟩
  obtain ⟨i⟩ := hf
  obtain ⟨n, ⟨e⟩⟩ := h𝒰 i
  refine ⟨n, ⟨(adicSheafEquivCondensedMod ℓ (𝒰.X i)).fullyFaithfulFunctor.preimageIso ?_⟩⟩
  exact (adicUpperStarCompCondensedModIso ℓ (𝒰.f i)).app F ≪≫ e ≪≫
    ((adicSheafEquivCondensedMod ℓ (𝒰.X i)).functor.mapBiproduct _ ≪≫
      biproduct.mapIso fun _ ↦ adicSheafEquivCondensedModUnitIso ℓ (𝒰.X i)).symm

/-- Extension of scalars along a morphism of condensed rings preserves local freeness. -/
theorem isLocallyFree_extendScalars_obj
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X : Scheme.{u}}
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (h : IsLocallyFree (condensedRingObj Λ X) M) :
    IsLocallyFree (condensedRingObj Λ' X)
      ((CategoryTheory.Mod.extendScalars (coefficientMap a X)).obj M) := by
  obtain ⟨𝒰, h𝒰⟩ := (isLocallyFree_iff _).1 h
  refine (isLocallyFree_iff _).2 ⟨𝒰, fun i ↦ ?_⟩
  exact ((h𝒰 i).map (CategoryTheory.Mod.extendScalars (coefficientMap a (𝒰.X i)))
    (CategoryTheory.Mod.extendScalarsObjRegularIso _)).of_iso ((pullIso a (𝒰.f i)).app M)

end Reduction

section Main

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K]
  [Algebra 𝒪 K] {P : CoefficientPresentation ℓ 𝒪 K} {Ω : Type u} [Field Ω]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- If the integral limit of a lisse system is locally free, its realization is a lisse
`ℓ`-adic sheaf placed in degree zero. -/
theorem exists_isAdicLisseSheaf_iso_realize_of_isLocallyFree (D : RealizationData P (Ω := Ω))
    (X : SeparatedFiniteType Ω) (S : LisseSystems 𝒪 X.base.left)
    (hM : IsLocallyFree (integralRing P X.base.left) ((integralLimit P X.base.left).obj S.obj)) :
    ∃ (F₀ : AdicSheaf ℓ X.base.left) (_ : IsAdicLisseSheaf F₀)
      (hc : IsConstructibleModuleObject (rationalRing ℓ X.base.left)
        ((adicSheafEquivCondensedMod ℓ X.base.left).functor.obj F₀)),
      Nonempty ((D.realize X).obj S ≅
        ⟨(DerivedCategory.singleFunctor _ 0).obj
          ((adicSheafEquivCondensedMod ℓ X.base.left).functor.obj F₀),
          boundedConstructible_singleFunctor_obj _ _ 0 _ hc⟩) := by
  let E := adicSheafEquivCondensedMod ℓ X.base.left
  let N := (CategoryTheory.Mod.extendScalars (rationalizationMap P X.base.left)).obj
    ((integralLimit P X.base.left).obj S.obj)
  have hN : IsLocallyFree (rationalRing ℓ X.base.left) N :=
    isLocallyFree_extendScalars_obj P.condensedMap hM
  let e : E.functor.obj (E.inverse.obj N) ≅ N := E.counitIso.app N
  have hF : IsLocallyFree (rationalRing ℓ X.base.left) (E.functor.obj (E.inverse.obj N)) :=
    hN.of_iso e.symm
  refine ⟨E.inverse.obj N, isAdicLisseSheaf_of_isLocallyFree hF,
    hF.isConstructibleModuleObject, ⟨?_⟩⟩
  refine (ObjectProperty.fullyFaithfulι _).preimageIso ?_
  exact Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _ hM.flat ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e.symm

end Main

/-- **The lattice step (Bhatt–Scholze, Lemma 6.8.2 and Proposition 6.8.4(1)).** For a lisse
reduction system `L` on `X₀`, the realization of the pulled-back system `S = L ⋙ p^*` on the
geometric fibre `X̄` is a lisse `ℓ`-adic sheaf placed in degree zero. -/
theorem fibreLattice : FibreLatticeStatement.{u} := by
  intro k _ _ X₀ _ _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ _ _ _ P D L
  exact exists_isAdicLisseSheaf_iso_realize_of_isLocallyFree D (geometricFibre k X₀)
    (fibreSystem X₀ D L) (isLocallyFree_integralLimit_of_isLisseReductionSystem P hℓ
      (fibreSystem X₀ D L).property)

end Langlands.Geometry.LambdaAdicWeilSheaf
