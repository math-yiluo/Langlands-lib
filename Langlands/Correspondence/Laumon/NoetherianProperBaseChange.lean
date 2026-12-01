import Langlands.Correspondence.Laumon.DerivedCompleteProperBaseChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeAmbient
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Constructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ReductionConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ReductionLowerStarEtaleOrigin
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull
import WeilConjectures.SixFunctors.NearbyCycles.ProperExchange

/-!
# Proper base change and proper exchange of nearby cycles on noetherian schemes

For a cartesian square `g' ≫ p = p' ≫ g` of noetherian schemes with `p` proper, the base change
morphism `Lg^* Rp_* ⟶ Rp'_* Lg'^*` is invertible at bounded constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.isIso_baseChangeMap_app_of_isProper_of_boundedConstructible`) and at
the `ℓ`-adic rationalizations `ℚ̄_ℓ ⊗ (E ⊗ K₀)` of bounded constructible `𝒪_E`-complexes `K₀`
(`ProEtale.CondensedRing.isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper`), hence
at every bounded constructible `ℚ̄_ℓ`-complex
(`ProEtale.CondensedRing.isIso_baseChangeMap_app_padicAlgCl_of_isProper_of_boundedConstructible`).

Let `φ : M.Hom N f f'` be a morphism of nearby-cycles models over `f : X ⟶ Y` and
`f' : X' ⟶ Y'`. Assume that `f` and the morphism `φ.total` of total spaces are both proper; that
`X`, `Y`, the special fibres `X'`, `Y'`, the total spaces and the geometric generic fibres of `M`
and `N` are noetherian; that the square of special fibres `IsPullback M.i f' φ.total N.i` and the
square of generic identifications `IsPullback M.ε φ.generic f N.ε` are cartesian; and that the
generic inclusion `M.j` of the source is quasi-compact and quasi-separated. Then the proper
exchange `Li^* Rj_* Lε^* Rf_* ⟶ Rf'_* Li^* Rj_* Lε^*` of nearby cycles
(`ProEtale.CondensedRing.NearbyCyclesModel.Hom.pushforwardExchange`) is invertible at the same
three kinds of complexes on `X`. Properness of `f` gives the base change along the square of
generic identifications, and properness of `φ.total` the base change along the square of special
fibres; neither follows from the other.

These are the proper base change theorem (SGA 4½, *Arcata*, IV, "Théorème de changement de base
pour un morphisme propre") for `ℓ`-adic coefficients on the pro-étale site, and its consequence for
nearby cycles (SGA 7 XIII (2.1.7.1), p. 101). The proofs: the integral case is
`ProEtale.CondensedRing.isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers`, since a
bounded constructible `𝒪_E`-complex on a noetherian scheme is bounded below, derived complete
(`ProEtale.derivedCompleteIntegers_of_boundedConstructible`) and has a constructible, hence étale
origin, first derived reduction. The rational cases transport the integral base change morphism
along `ℚ̄_ℓ ⊗ (E ⊗ -)` (`ProEtale.CondensedRing.isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral`).
For nearby cycles, the proper exchange is invertible once the base change morphisms of the square
of generic identifications at `K` and of the square of special fibres at `Rj_* Lε^* K` are
(`ProEtale.CondensedRing.NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isIso_baseChangeMap`);
the second complex is again bounded below and derived complete with a first derived reduction of
étale origin (`ProEtale.CondensedRing.plusEtaleOrigin_derivedReduction_rightDerivedLowerStar_obj`),
and in the rational case it is the rationalization of `Rj_* Lε^* K₀`, because `Rj_*` commutes with
the rationalizations of bounded below complexes
(`ProEtale.CondensedRing.isIso_derivedPushHom_app_padicIntegers_of_isGE`,
`ProEtale.CondensedRing.isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`)
and `Lε^*` commutes with every change of coefficients
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso`).
-/

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Square

variable {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}
  [IsNoetherian X] [IsNoetherian Y] [IsNoetherian X'] [IsNoetherian Y'] [IsProper p]

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper base change for bounded constructible `𝒪_E`-complexes** on noetherian schemes: for
a cartesian square `g' ≫ p = p' ≫ g` of noetherian schemes with `p` proper, the base change
morphism `Lg^* Rp_* R ⟶ Rp'_* Lg'^* R` is an isomorphism at every bounded constructible
`𝒪_E`-complex `R`. -/
theorem isIso_baseChangeMap_app_of_isProper_of_boundedConstructible
    (E : FiniteIntermediateField ℓ) (hsq : IsPullback g' p' p g)
    (R : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hR : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) R) :
    IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E.1) hsq.toCommSq).app R) := by
  obtain ⟨n, hn⟩ := hR.1.1
  have : R.IsGE n := hn
  exact isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers ℓ E hsq R n
    (derivedCompleteIntegers_of_boundedConstructible hR)
    (boundedConstructible_derivedReduction_obj X ℓ E R hR).plusEtaleOrigin

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper base change at the rationalization of a bounded constructible `𝒪_E`-complex**:
for a cartesian square of noetherian schemes with `p` proper, the base change morphism with
coefficients `ℚ̄_ℓ` is an isomorphism at every complex `K` isomorphic to the rationalization
`ℚ̄_ℓ ⊗ (E ⊗ K₀)` of a bounded constructible `𝒪_E`-complex `K₀`. -/
theorem isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper
    (E : FiniteIntermediateField ℓ) (hsq : IsPullback g' p' p g)
    (K₀ : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hK₀ : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) K₀)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))}
    (e : (Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
        X)).leftDerivedFunctor.obj ((Mod.extendScalars (coefficientMap
          (padicIntegersRingObjToContinuousMapRingObj ℓ E) X)).leftDerivedFunctor.obj K₀) ≅ K) :
    IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) hsq.toCommSq).app K) := by
  have : IsProper p' := MorphismProperty.of_isPullback (P := @IsProper) hsq inferInstance
  obtain ⟨n, hn⟩ := hK₀.1.1
  have : K₀.IsGE n := hn
  have key := isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral ℓ hsq.toCommSq E K₀ n
    (isIso_baseChangeMap_app_of_isProper_of_boundedConstructible ℓ E hsq K₀ hK₀) e
  cast_proofs key

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper base change for bounded constructible `ℚ̄_ℓ`-complexes** on noetherian schemes: for
a cartesian square `g' ≫ p = p' ≫ g` of noetherian schemes with `p` proper, the base change
morphism `Lg^* Rp_* K ⟶ Rp'_* Lg'^* K` is an isomorphism at every bounded constructible
`ℚ̄_ℓ`-complex `K`. -/
theorem isIso_baseChangeMap_app_padicAlgCl_of_isProper_of_boundedConstructible
    (hsq : IsPullback g' p' p g)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K) :
    IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) hsq.toCommSq).app K) := by
  obtain ⟨E, K₀, ⟨e⟩⟩ := exists_padicAlgCl_iso_integralModel_obj ℓ X K hK
  exact isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper ℓ E hsq K₀.obj
    K₀.property e

end Square

namespace NearbyCyclesModel.Hom

variable {X Y X' Y' : Scheme.{u}} {M : NearbyCyclesModel X X'} {N : NearbyCyclesModel Y Y'}
  {f : X ⟶ Y} {f' : X' ⟶ Y'} (φ : M.Hom N f f')
  [IsNoetherian X] [IsNoetherian Y] [IsNoetherian X'] [IsNoetherian Y']
  [IsNoetherian M.total] [IsNoetherian N.total] [IsNoetherian M.generic] [IsNoetherian N.generic]
  [QuasiCompact M.j] [QuasiSeparated M.j] [IsProper f] [IsProper φ.total]

omit [IsNoetherian X] [IsNoetherian Y] [IsNoetherian N.generic] [IsProper f] in
set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- Let `φ.total` be proper; let the special fibres `X'`, `Y'`, the total spaces of `M` and `N`
and the geometric generic fibre of `M` be noetherian; let `M.j` be quasi-compact and
quasi-separated; and let the square of special fibres `hi` be cartesian. Then the base change
morphism of the square of special fibres is an isomorphism with integral coefficients at
`Rj_* L₀` for a bounded constructible `𝒪_E`-complex `L₀` on the geometric generic fibre of the
source. -/
theorem isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible
    (E : FiniteIntermediateField ℓ) (hi : IsPullback M.i f' φ.total N.i)
    (L₀ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology M.generic) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) M.generic)))
    (hL₀ : boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) M.generic) L₀) :
    IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E.1) φ.commSq_i).app
      ((R((M.j)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj L₀)) := by
  obtain ⟨n, hn⟩ := hL₀.1.1
  have : L₀.IsGE n := hn
  have : ((R((M.j)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj L₀).IsGE n :=
    ((M.j)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧).isGE_rightDerivedFunctor_obj L₀ _
  have hc := derivedCompleteIntegers_rightDerivedLowerStar_obj M.j
    (derivedCompleteIntegers_of_boundedConstructible hL₀)
  have he := plusEtaleOrigin_derivedReduction_rightDerivedLowerStar_obj ℓ E M.j L₀ n
    (boundedConstructible_derivedReduction_obj M.generic ℓ E _ hL₀).plusEtaleOrigin
  have key := isIso_baseChangeMap_app_of_isProper_of_derivedCompleteIntegers ℓ E hi _ n hc he
  exact_mod_proofs key

omit [IsNoetherian X] [IsNoetherian Y] [IsNoetherian N.generic] [IsProper f] in
set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- Under the hypotheses of
`NearbyCyclesModel.Hom.isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible`
(`φ.total` proper, noetherian special fibres, total spaces and geometric generic fibre of the
source, `M.j` quasi-compact and quasi-separated, `hi` cartesian), the base change morphism of the
square of special fibres is an isomorphism with coefficients `ℚ̄_ℓ` at `Rj_* L` whenever `L` is
isomorphic to the rationalization `ℚ̄_ℓ ⊗ (E ⊗ L₀)` of a bounded constructible `𝒪_E`-complex
`L₀` on the geometric generic fibre of the source. -/
theorem isIso_baseChangeMap_commSq_i_app_lowerStar_padicAlgCl
    (E : FiniteIntermediateField ℓ) (hi : IsPullback M.i f' φ.total N.i)
    (L₀ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology M.generic) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) M.generic)))
    (hL₀ : boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) M.generic) L₀)
    {L : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology M.generic) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) M.generic))}
    (e₀ : (Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
      M.generic)).leftDerivedFunctor.obj ((Mod.extendScalars (coefficientMap
        (padicIntegersRingObjToContinuousMapRingObj ℓ E) M.generic)).leftDerivedFunctor.obj L₀) ≅
      L) :
    IsIso ((baseChangeMap (Profinite.padicAlgClRingObj ℓ) φ.commSq_i).app
      ((R((M.j)_*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj L)) := by
  have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) hi inferInstance
  obtain ⟨n, hn⟩ := hL₀.1.1
  have : L₀.IsGE n := hn
  have : ((R((M.j)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧)).obj L₀).IsGE n :=
    ((M.j)_*⟦Profinite.padicIntegersRingObj ℓ E.1⟧).isGE_rightDerivedFunctor_obj L₀ _
  have h₀ := φ.isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible ℓ E hi L₀ hL₀
  have := isGE_leftDerivedFunctor_extendScalars_obj
    (padicIntegersRingObjToContinuousMapRingObj ℓ E) L₀ n
  have h₁ := isIso_derivedPushHom_app_padicIntegers_of_isGE ℓ E M.j L₀ n
  have h₂ := isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE ℓ E M.j
    ((Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E)
      M.generic)).leftDerivedFunctor.obj L₀) n
  have e' := (Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
      M.total)).leftDerivedFunctor.mapIso
        (asIso ((derivedPushHom (padicIntegersRingObjToContinuousMapRingObj ℓ E) M.j).app
          L₀)) ≪≫
    asIso ((derivedPushHom (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) M.j).app
      ((Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E)
        M.generic)).leftDerivedFunctor.obj L₀)) ≪≫
    (R((M.j)_*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapIso e₀
  have key := isIso_baseChangeMap_app_padicAlgCl_of_isIso_integral ℓ hi.toCommSq E _ n
    (by exact_mod_proofs h₀) e'
  exact_mod_proofs key

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper exchange of nearby cycles for bounded constructible `𝒪_E`-complexes**: let
`φ : M.Hom N f f'` be a morphism of nearby-cycles models over `f : X ⟶ Y` and `f' : X' ⟶ Y'`
such that `f` and `φ.total` are proper; `X`, `Y`, the special fibres `X'`, `Y'`, the total spaces
and the geometric generic fibres of `M` and `N` are noetherian; the square of special fibres `hi`
and the square of generic identifications `hε` are cartesian; and `M.j` is quasi-compact and
quasi-separated. Then the pushforward exchange of nearby cycles is an isomorphism at every
bounded constructible `𝒪_E`-complex on `X`. -/
theorem isIso_pushforwardExchange_app_of_boundedConstructible
    (E : FiniteIntermediateField ℓ) (hi : IsPullback M.i f' φ.total N.i)
    (hε : IsPullback M.ε φ.generic f N.ε)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) K) :
    IsIso ((φ.pushforwardExchange (Profinite.padicIntegersRingObj ℓ E.1)).app K) := by
  have h₁ := isIso_baseChangeMap_app_of_isProper_of_boundedConstructible ℓ E hε K hK
  have h₂ := φ.isIso_baseChangeMap_commSq_i_app_lowerStar_of_boundedConstructible ℓ E hi _
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ M.ε K hK)
  have h₃ := φ.isIso_pushforwardExchange_app_of_isIso_baseChangeMap _ K (by cast_proofs h₁)
    (by cast_proofs h₂)
  cast_proofs h₃

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper exchange of nearby cycles at the rationalization of a bounded constructible
`𝒪_E`-complex**: under the hypotheses of
`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_boundedConstructible`, the pushforward
exchange of nearby cycles with coefficients `ℚ̄_ℓ` is an isomorphism at every complex `K`
isomorphic to the rationalization `ℚ̄_ℓ ⊗ (E ⊗ K₀)` of a bounded constructible `𝒪_E`-complex
`K₀`. -/
theorem isIso_pushforwardExchange_app_padicAlgCl_rationalization
    (E : FiniteIntermediateField ℓ) (hi : IsPullback M.i f' φ.total N.i)
    (hε : IsPullback M.ε φ.generic f N.ε)
    (K₀ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X)))
    (hK₀ : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X) K₀)
    {K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))}
    (e : (Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
        X)).leftDerivedFunctor.obj ((Mod.extendScalars (coefficientMap
          (padicIntegersRingObjToContinuousMapRingObj ℓ E) X)).leftDerivedFunctor.obj K₀) ≅ K) :
    IsIso ((φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K) := by
  have h₁ := isIso_baseChangeMap_app_padicAlgCl_rationalization_of_isProper ℓ E hε K₀ hK₀ e
  have e₀ := (Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
      M.generic)).leftDerivedFunctor.mapIso
        ((derivedUpperStarExtendScalarsIso (padicIntegersRingObjToContinuousMapRingObj ℓ E)
          M.ε).app K₀) ≪≫
    (derivedUpperStarExtendScalarsIso (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) M.ε).app
      ((Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E)
        X)).leftDerivedFunctor.obj K₀) ≪≫
    (L((M.ε)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapIso e
  have h₂ := φ.isIso_baseChangeMap_commSq_i_app_lowerStar_padicAlgCl ℓ E hi _
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ M.ε K₀ hK₀) e₀
  have h₃ := φ.isIso_pushforwardExchange_app_of_isIso_baseChangeMap _ K (by cast_proofs h₁)
    (by cast_proofs h₂)
  cast_proofs h₃

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **Proper exchange of nearby cycles for bounded constructible `ℚ̄_ℓ`-complexes**: under the
hypotheses of `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_boundedConstructible`, the
pushforward exchange of nearby cycles with coefficients `ℚ̄_ℓ` is an isomorphism at every bounded
constructible `ℚ̄_ℓ`-complex. -/
theorem isIso_pushforwardExchange_app_padicAlgCl_of_boundedConstructible
    (hi : IsPullback M.i f' φ.total N.i) (hε : IsPullback M.ε φ.generic f N.ε)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K) :
    IsIso ((φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K) := by
  obtain ⟨E, K₀, ⟨e⟩⟩ := exists_padicAlgCl_iso_integralModel_obj ℓ X K hK
  exact φ.isIso_pushforwardExchange_app_padicAlgCl_rationalization ℓ E hi hε K₀.obj K₀.property e

end NearbyCyclesModel.Hom

end AlgebraicGeometry.ProEtale.CondensedRing
