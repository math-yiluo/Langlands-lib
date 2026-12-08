import Langlands.Shimura.PEL.HarrisKottwitzUniformizerStageMaps

/-! # The uniformizer comparison on cohomology limits and their operators -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage
  EtaleProductRingProjection
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X : Scheme.{0}}
variable {π : CoefficientIntegers l.1}
variable (L : ℕᵒᵖ ⥤ ModuleSheaf X (HarrisCoefficientIntegers K p))

local notation "A" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "factors" => fun j : FinitePlacesAbove K p => CoefficientIntegers j.1
local notation "ev" => Pi.evalRingHom factors l
local notation "Ext" => ModuleCat.extendScalars ev
local notation "Proj" => sheafExtendScalars ev X
local notation "U" => cmHarrisUniformizerReduction l π L
local notation "pos[" i "]" => op ((i).unop + 1)

private theorem monotoneSucc : Monotone Nat.succ := fun _ _ h => Nat.succ_le_succ h

local notation "shift" => monotoneSucc.functor.op

private theorem projectedPowerCokernel {m : ℕ} (hL : IsPowerCokernelSystem (m : A) L id) :
    IsPowerCokernelSystem (m : O) (L ⋙ Proj) id := by
  have : (sheafRestrictScalars ev X).Additive :=
    { map_add := by
        intros
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext Z
        rfl }
  have : (Proj).Additive := (sheafExtendRestrictScalarsAdj ev X).left_adjoint_additive
  exact IsPowerCokernelSystem.map Proj (by
    intro n G
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Functor.map_nsmul, (Proj).map_id]) hL

private theorem le_exponent_mul {e : ℕ} (he : 0 < e) (n : ℕ) : n ≤ e * n := by
  simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ e from he)

variable {m e : ℕ} (he : 0 < e)
variable (hπ : Associated (m : CoefficientIntegers l.1) (π ^ e))
variable (hL : IsPowerCokernelSystem (m : HarrisCoefficientIntegers K p) L id) (q : ℕ)

/-- The projected limit of Harris cohomology agrees with cohomology of
the positive uniformizer reductions in the inverse limit. -/
def cmHarrisUniformizerCohomologyLimitIso :
    (Ext).obj (limit (L ⋙ cohomology X A q)) ≅ limit (U ⋙ cohomology X O q) := by
  classical
  let H := cohomology X O q
  let Q := refinedPowerSystem π (L ⋙ Proj)
  let E := cohomologyFactorLimitIso factors l X L q
  let E' := refinedPowerLimitIso π (L ⋙ Proj)
    (show Monotone (e * ·) from fun _ _ h => Nat.mul_le_mul_left e h) (le_exponent_mul he)
    (IsPowerCokernelSystem.of_associated_pow hπ (projectedPowerCokernel l L hL)) H
  have : (shift).Initial := initial_of_le_reindex monotoneSucc Nat.le_succ
  let E'' : limit (Q ⋙ H) ≅ limit (U ⋙ H) :=
    (Functor.Initial.limitIso shift (Q ⋙ H)).symm ≪≫
      HasLimit.isoOfNatIso (Functor.associator shift Q H).symm
  exact E ≪≫ E' ≪≫ E''

/-- The limit comparison is induced by the maps to each positive
uniformizer stage at the same index. -/
@[reassoc]
theorem cmHarrisUniformizerCohomologyLimitIso_hom_π (i : ℕᵒᵖ) :
    (cmHarrisUniformizerCohomologyLimitIso l L he hπ hL q).hom ≫ limit.π (U ⋙ cohomology X O q) i =
      (Ext).map (limit.π (L ⋙ cohomology X A q) pos[i]) ≫
        cmHarrisUniformizerCohomologyStageMap l π L q i := by
  classical
  simp only [cmHarrisUniformizerCohomologyLimitIso, Iso.trans_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, Iso.symm_hom, Functor.associator_inv_app,
    Functor.Initial.limitIso_inv, Category.comp_id, limit.pre_π, cmHarrisUniformizerCohomologyStageMap,
    refinedPowerLimitIso_hom_eq_limMap, limMap_π, Functor.whiskerRight_app]
  rw [cohomologyFactorLimitIso_hom_π_assoc factors l X L q ((shift).obj i)]
  rfl

/-- Stagewise compatibility of two cohomology operators implies compatibility
on projected limits under the uniformizer comparison. -/
theorem cmHarrisUniformizerCohomologyLimitIso_intertwines
    (T : L ⋙ cohomology X A q ⟶ L ⋙ cohomology X A q)
    (T' : U ⋙ cohomology X O q ⟶ U ⋙ cohomology X O q)
    (h : ∀ i : ℕᵒᵖ, (Ext).map (T.app pos[i]) ≫ cmHarrisUniformizerCohomologyStageMap l π L q i =
      cmHarrisUniformizerCohomologyStageMap l π L q i ≫ T'.app i) :
    (Ext).map (limMap T) ≫ (cmHarrisUniformizerCohomologyLimitIso l L he hπ hL q).hom =
      (cmHarrisUniformizerCohomologyLimitIso l L he hπ hL q).hom ≫ limMap T' := by
  apply limit.hom_ext
  intro i
  rw [Category.assoc, cmHarrisUniformizerCohomologyLimitIso_hom_π,
    ← (Ext).map_comp_assoc, limMap_π, (Ext).map_comp, Category.assoc, h,
    Category.assoc, limMap_π, cmHarrisUniformizerCohomologyLimitIso_hom_π_assoc]

private theorem trace_cancelBaseChange_of_intertwines
    {R S F M N : Type} [CommRing R] [CommRing S] [Field F]
    [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (e : S ⊗[R] M ≃ₗ[S] N) (T : M →ₗ[R] M) (T' : N →ₗ[S] N)
    (h : ∀ m : M, e (1 ⊗ₜ T m) = T' (e (1 ⊗ₜ m))) :
    LinearMap.trace F _ (T.baseChange F) = LinearMap.trace F _ (T'.baseChange F) := by
  let eF : F ⊗[R] M ≃ₗ[F] F ⊗[S] N :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S F F M).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (.refl F F) e)
  have he (x : F) (m : M) : eF (x ⊗ₜ m) = x ⊗ₜ e (1 ⊗ₜ m) := by
    simp only [eF, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  have hF : eF.toLinearMap.comp (T.baseChange F) = (T'.baseChange F).comp eF.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro x m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, he, h]
  have hc : eF.conj (T.baseChange F) = T'.baseChange F := by
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun hF (eF.symm x)
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using hx
  exact (LinearMap.trace_conj' _ eF).symm.trans (congrArg (LinearMap.trace F _) hc)

include he hπ hL in
/-- The traces on the Harris λ-space and on the inverse limit of the
uniformizer-power reductions agree for stagewise intertwined operators. -/
theorem cmHarrisUniformizerCohomology_trace
    (T : L ⋙ cohomology X A q ⟶ L ⋙ cohomology X A q)
    (T' : U ⋙ cohomology X O q ⟶ U ⋙ cohomology X O q)
    (h : ∀ i : ℕᵒᵖ, (Ext).map (T.app pos[i]) ≫ cmHarrisUniformizerCohomologyStageMap l π L q i =
      cmHarrisUniformizerCohomologyStageMap l π L q i ≫ T'.app i) :
    letI := harrisCoefficientComponentAlgebra K p l
    LinearMap.trace (FiniteCompletion K l.1) _ ((limMap T).hom.baseChange (FiniteCompletion K l.1)) =
      LinearMap.trace (FiniteCompletion K l.1) _ ((limMap T').hom.baseChange (FiniteCompletion K l.1)) := by
  let := harrisCoefficientComponentAlgebra K p l
  let : Algebra A O := (ev).toAlgebra
  let : IsScalarTower A O (FiniteCompletion K l.1) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := cmHarrisUniformizerCohomologyLimitIso l L he hπ hL q
  have hlim := cmHarrisUniformizerCohomologyLimitIso_intertwines l L he hπ hL q T T' h
  apply trace_cancelBaseChange_of_intertwines (F := FiniteCompletion K l.1) e.toLinearEquiv
  intro m
  exact congrArg (fun t => t ((1 : O) ⊗ₜ[A] m)) hlim

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
