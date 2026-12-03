import Langlands.GroupScheme.IntegralModel.SchemeMorphismExtension
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.IntegralModel.ValuedCoefficientDescent
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Extension of scheme morphisms from maximal-unramified integral points -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.LocalGalois.Separable
open scoped ValuativeRel

namespace Langlands.GroupScheme.IntegralModel

private theorem exists_schemeHom_of_coefficientExtension
    {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G) (N : IntegralModel R K H) (f : G.X ⟶ H.X)
    (A L : Type u) [CommRing A] [IsDomain A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
    [Flat (Spec.algebraMap R A)] [Surjective (Spec.algebraMap R A)]
    (φ : (M.baseChange A L).group.X ⟶ (N.baseChange A L).group.X)
    (hφ : (Over.pullback (Spec.algebraMap A L)).map φ =
      (M.baseChange A L).genericIso.hom.hom.hom ≫
        (Over.pullback (Spec.algebraMap K L)).map f ≫
          (N.baseChange A L).genericIso.inv.hom.hom) :
    ∃ ψ : M.group.X ⟶ N.group.X, (Over.pullback (Spec.algebraMap R K)).map ψ =
      M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom := by
  have : Flat (Spec.algebraMap A L) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat L (nonZeroDivisors A)
  have : IsPreimmersion (Spec.algebraMap R K) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  let a : (M.baseChange A L).group.X.left ⟶ M.group.X.left :=
    pullback.fst M.group.X.hom (Spec.algebraMap R A)
  let i := pullback.fst (M.baseChange A L).group.X.hom (Spec.algebraMap A L)
  let k := pullback.fst M.group.X.hom (Spec.algebraMap R K)
  let j := pullback.fst N.group.X.hom (Spec.algebraMap R K)
  let h := φ.left ≫ pullback.fst N.group.X.hom (Spec.algebraMap R A)
  let f₀ := M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom
  let eL := (Over.forget _).mapIso ((Grp.forget _).mapIso (M.baseChange A L).genericIso)
  let eM := (Over.forget _).mapIso ((Grp.forget _).mapIso M.genericIso)
  let c := (M.baseChange A L).genericIso.hom.hom.hom.left ≫
    pullback.fst G.X.hom (Spec.algebraMap K L) ≫ M.genericIso.inv.hom.hom.left
  have hc : c ≫ k = i ≫ a := by
    simp only [c, k, Category.assoc]
    exact M.baseChangeGenericIso_hom_fst A L
  have hh : h ≫ N.group.X.hom = a ≫ M.group.X.hom := by
    dsimp only [h, a]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (fun g => g ≫ Spec.algebraMap R A) (Over.w φ)).trans
      pullback.condition.symm
  let eN := (Over.forget _).mapIso ((Grp.forget _).mapIso (N.baseChange A L).genericIso)
  have hN :
      eN.inv ≫ pullback.fst (N.baseChange A L).group.X.hom (Spec.algebraMap A L) ≫
          pullback.fst N.group.X.hom (Spec.algebraMap R A) =
        pullback.fst H.X.hom (Spec.algebraMap K L) ≫ N.genericIso.inv.hom.hom.left ≫ j :=
    (Iso.inv_comp_eq eN).mpr (N.baseChangeGenericIso_hom_fst A L).symm
  have hg : i ≫ h = c ≫ (f₀.left ≫ j) := by
    have hφ' := congrArg (fun z => z.left ≫
      pullback.fst (N.baseChange A L).group.X.hom (Spec.algebraMap A L) ≫
        pullback.fst N.group.X.hom (Spec.algebraMap R A)) hφ
    simp only [Over.pullback_map_left, Over.comp_left, pullback.lift_fst_assoc,
      Category.assoc] at hφ'
    change i ≫ h = (M.baseChange A L).genericIso.hom.hom.hom.left ≫
      ((Over.pullback (Spec.algebraMap K L)).map f).left ≫ eN.inv ≫
        pullback.fst (N.baseChange A L).group.X.hom (Spec.algebraMap A L) ≫
          pullback.fst N.group.X.hom (Spec.algebraMap R A) at hφ'
    rw [hN] at hφ'
    have hp : ((Over.pullback (Spec.algebraMap K L)).map f).left ≫
        pullback.fst H.X.hom (Spec.algebraMap K L) =
        pullback.fst G.X.hom (Spec.algebraMap K L) ≫ f.left :=
      pullback.lift_fst _ _ _
    simp only [reassoc_of% hp] at hφ'
    simp only [c, f₀, Over.comp_left, Category.assoc]
    change i ≫ h = _ ≫ _ ≫ eM.inv ≫ eM.hom ≫ f.left ≫
      N.genericIso.inv.hom.hom.left ≫ j
    rw [eM.inv_hom_id_assoc]
    exact hφ'
  have hrel : pullback.fst a a ≫ h = pullback.snd a a ≫ h :=
    GenericCoefficientDescent.relation_eq_of_generic_factor
      a i M.group.X.hom N.group.X.hom h hh k c (f₀.left ≫ j) hc hg
  let d := EffectiveEpi.desc a h fun l r w => by
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (fun q => pullback.lift l r w ≫ q) hrel
  have hd : a ≫ d = h := EffectiveEpi.fac _ _ _
  have hw : d ≫ N.group.X.hom = M.group.X.hom := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, hd, hh]
  let ψ : M.group.X ⟶ N.group.X := Over.homMk d hw
  refine ⟨ψ, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, pullback.lift_fst]
    change k ≫ d = f₀.left ≫ j
    have : Flat (Spec.algebraMap K L) := (fieldExtension_fpqc K L).2.1
    have : Surjective (Spec.algebraMap K L) := (fieldExtension_fpqc K L).1
    have : QuasiCompact (Spec.algebraMap K L) := (fieldExtension_fpqc K L).2.2
    have : Epi c := by
      change Epi (eL.hom ≫ pullback.fst G.X.hom (Spec.algebraMap K L) ≫ eM.inv)
      infer_instance
    apply (cancel_epi c).mp
    rw [← Category.assoc, hc, Category.assoc, hd, hg]
  · exact (Over.w ((Over.pullback (Spec.algebraMap R K)).map ψ)).trans (Over.w f₀).symm

open GaloisPointComparison in
/-- A scheme map of the generic groups extends when it preserves the integral
points of the models after actual maximal-unramified base change. -/
theorem exists_schemeHom_of_unramifiedIntegralPoints
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F H)
    (hM : M.IsSmooth) (f : G.X ⟶ H.X)
    (hf : ∀ g ∈ M.baseChangeUnramified.integralPoints,
      (g ≫ (Over.pullback (baseMap F (inertiaFixedField F))).map f :
        rationalPoints (baseChanged F (inertiaFixedField F) H)) ∈
        N.baseChangeUnramified.integralPoints) :
    ∃ φ : M.group.X ⟶ N.group.X, (Over.pullback (Spec.algebraMap ↥𝒪[F] F)).map φ =
      M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (residueToFixedField F).toAlgebra
  let : IsAlgClosure 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    fixedFieldResidueIsAlgClosure F
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    IsAlgClosure.isAlgClosed 𝓀[F]
  let : Flat (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
    (valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)).2.1
  let : Surjective (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
    (valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)).1
  obtain ⟨φ, hφ⟩ := exists_schemeHom_of_integralPoints
    M.baseChangeUnramified N.baseChangeUnramified
    (M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM) _ hf
  exact exists_schemeHom_of_coefficientExtension M N f
    (fixedFieldIntegers F) (inertiaFixedField F) φ hφ

end Langlands.GroupScheme.IntegralModel
