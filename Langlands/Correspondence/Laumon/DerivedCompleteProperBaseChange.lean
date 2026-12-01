import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperComplete
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Basic

/-!
# Proper base change for derived complete integral complexes on qcqs schemes

Let `g' ≫ p = p' ≫ g` be a cartesian square of quasi-compact quasi-separated schemes with `p`
proper. For a bounded below derived complete `𝒪_E`-complex `R` (`ProEtale.derivedCompleteIntegers`)
whose first derived reduction `R ⊗ᴸ 𝔽_E` is of étale origin, the base change morphism
`Lg^* Rp_* R ⟶ Rp'_* Lg'^* R` is an isomorphism
(`ProEtale.CondensedRing.isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers`).

This is blueprint `proposition-proper-base-change-complete-integral` of weil-conjectures, in the
form where the completeness of both sides comes from the stability of derived complete complexes
under `Rf_*` and, between quasi-compact quasi-separated schemes, under `Lf^*`
(`ProEtale.derivedCompleteIntegers_rightDerivedLowerStar_obj`,
`ProEtale.derivedCompleteIntegers_leftDerivedUpperStar_obj`), instead of from the preservation of
countable products by the pullbacks (as in
`ProEtale.CondensedRing.isIso_baseChangeMap_app_of_isProper_of_isDerivedAdicComplete`).

The proof: the first derived reduction of the base change morphism is the base change morphism
with coefficients `𝔽_E` at `R ⊗ᴸ 𝔽_E`
(`ProEtale.CondensedRing.nonempty_arrowIso_derivedReduction_map_exchangeRight`), invertible by
proper base change for torsion coefficients (`ProEtale.isIso_derivedBaseChangeMap_app_of_isProper`).
A morphism of derived complete complexes whose first derived reduction is invertible is invertible
(`ProEtale.isIso_of_derivedCompleteIntegers_of_isIso_derivedReduction_map`, derived Nakayama).
-/

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)
  {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper base change for derived complete integral complexes** between quasi-compact
quasi-separated schemes: for a cartesian square `g' ≫ p = p' ≫ g` of quasi-compact
quasi-separated schemes with `p` proper, and a bounded below derived complete `𝒪_E`-complex `R`
whose first derived reduction is of étale origin, the base change morphism
`Lg^* Rp_* R ⟶ Rp'_* Lg'^* R` is an isomorphism. -/
theorem isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers [IsProper p]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace Y'] [QuasiSeparatedSpace Y']
    (hsq : IsPullback g' p' p g)
    (R : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X))) (n : ℤ) [R.IsGE n]
    (hR : derivedCompleteIntegers ℓ E X R)
    (hR₁ : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) X
      ((derivedReduction X ℓ E).obj R)) :
    IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E.1) hsq.toCommSq).app R) := by
  have : Finite (ResidueFieldCoeff.{u} ℓ E) :=
    inferInstanceAs (Finite (ULift.{u + 1} (PadicAlgCl.integersResidueField ℓ E.1)))
  have hred : IsIso ((derivedReduction Y' ℓ E).map
      ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E.1) hsq.toCommSq).app R)) := by
    unfold baseChangeMap
    have e := (nonempty_arrowIso_derivedReduction_map_exchangeRight ℓ E hsq.toCommSq R n).some
    have h₃ : IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E))
        hsq.toCommSq).app ((derivedReduction X ℓ E).obj R)) :=
      isIso_derivedBaseChangeMap_app_of_isProper _ hsq _ hR₁
    have key := isIso_of_nonempty_arrowIso_map (𝟭 _) h₃ ⟨e.symm⟩
    exact_mod_proofs key
  exact isIso_of_derivedCompleteIntegers_of_isIso_derivedReduction_map _
    (derivedCompleteIntegers_leftDerivedUpperStar_obj g
      (derivedCompleteIntegers_rightDerivedLowerStar_obj p hR))
    (derivedCompleteIntegers_rightDerivedLowerStar_obj p'
      (derivedCompleteIntegers_leftDerivedUpperStar_obj g' hR)) hred

end AlgebraicGeometry.ProEtale.CondensedRing
