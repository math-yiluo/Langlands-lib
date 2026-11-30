import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullCube
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullUnit
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite

/-!
# The direct-image comparison for a change of coefficients

For a flat coefficient change `a`, the pullback comparison `derivedUpperStarExtendScalarsIso a f`
of weil-conjectures, defined for arbitrary coefficient changes, is the flat comparison
`derivedPullIso a f`, so their mates `derivedUpperStarExtendScalarsPushHom a f` and
`derivedPushHom a f` agree. The weil-conjectures invertibility theorems for `derivedPushHom`
along `𝒪_L ⟶ L` and `L ⟶ ℚ̄_ℓ`, and for the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, are restated for
`derivedUpperStarExtendScalarsPushHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

section Mates

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂}

/-- A square `α' : G ⋙ L₂ ⟶ L₁ ⋙ H` equals a square `α` whose mate is `β` as soon as `α'`
satisfies the unit identity characterizing the mates of `β`. -/
theorem twoSquare_eq_of_mateEquiv_eq_of_unit (α α' : TwoSquare G L₁ L₂ H)
    (β : TwoSquare R₁ H G R₂) (hα : mateEquiv adj₁ adj₂ α = β)
    (h : ∀ c : C, G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α'.app c)) :
    α' = α := by
  have hα' : α = (mateEquiv adj₁ adj₂).symm β := by rw [← hα, Equiv.symm_apply_apply]
  subst hα'
  ext c
  apply (adj₂.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← h c]
  exact unit_mateEquiv_symm adj₁ adj₂ β c

end Mates

section Flat

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  [∀ X : Scheme.{u}, PreservesFiniteLimits (CategoryTheory.Mod.extendScalars (coefficientMap a X))]
  {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a flat coefficient change, the pullback comparison `derivedUpperStarExtendScalarsIso`,
defined for arbitrary coefficient changes, is the flat comparison `derivedPullIso`. -/
theorem derivedUpperStarExtendScalarsIso_eq_derivedPullIso :
    derivedUpperStarExtendScalarsIso a f = derivedPullIso a f :=
  Iso.ext (twoSquare_eq_of_mateEquiv_eq_of_unit _ _ _ (mateEquiv_derivedPullIso_hom a f)
    (upperStar_map_unit_comp_derivedComapLeftDerivedUpperStarIso_hom_app a f))

/-- For a flat coefficient change, the direct-image comparison
`derivedUpperStarExtendScalarsPushHom` is the flat comparison `derivedPushHom`. -/
theorem derivedPushHom_eq_derivedUpperStarExtendScalarsPushHom :
    derivedPushHom a f = derivedUpperStarExtendScalarsPushHom a f := by
  rw [derivedPushHom_eq_mateEquiv, ← derivedUpperStarExtendScalarsIso_eq_derivedPullIso]
  rfl

/-- For a flat coefficient change, `derivedUpperStarExtendScalarsPushHom a f` is invertible at
`K` whenever `derivedPushHom a f` is. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_of_isIso
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) [IsIso ((derivedPushHom a f).app K)] :
    IsIso ((derivedUpperStarExtendScalarsPushHom a f).app K) := by
  rw [← derivedPushHom_eq_derivedUpperStarExtendScalarsPushHom]
  infer_instance

end Flat

section Reduction

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ)
  {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, the direct-image comparison is the weil-conjectures map
`derivedLowerStarIntegersModPowReduction`: both are the mate of the inverse of the same pullback
isomorphism. -/
theorem derivedUpperStarExtendScalarsPushHom_integersModPow :
    derivedUpperStarExtendScalarsPushHom (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f =
      derivedLowerStarIntegersModPowReduction ℓ E n f :=
  rfl

/-- For the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, the direct-image comparison is invertible for every
morphism of schemes. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_integersModPow :
    IsIso (derivedUpperStarExtendScalarsPushHom
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f) := by
  rw [derivedUpperStarExtendScalarsPushHom_integersModPow]
  exact isIso_derivedLowerStarIntegersModPowReduction ℓ E n f

end Reduction

section Rational

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) {X Y : Scheme.{u}}
  (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- For `𝒪_L ⟶ L` and a quasi-compact quasi-separated morphism, the direct-image comparison is
invertible at bounded below complexes. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X))) (n : ℤ) [K.IsGE n] :
    IsIso ((derivedUpperStarExtendScalarsPushHom
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) f).app K) := by
  have := isIso_derivedPushHom_app_padicIntegers_of_isGE ℓ E f K n
  exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_isIso _ f K

/-- For `L ⟶ ℚ̄_ℓ` and a quasi-compact quasi-separated morphism, the direct-image comparison is
invertible at bounded below complexes. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj E.1) X))) (n : ℤ) [K.IsGE n] :
    IsIso ((derivedUpperStarExtendScalarsPushHom
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) f).app K) := by
  have := isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE ℓ E f K n
  exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_isIso _ f K

end Rational

end AlgebraicGeometry.ProEtale.CondensedRing
