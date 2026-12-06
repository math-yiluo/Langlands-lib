import Langlands.Algebra.EnvelopingTensorSection
import Langlands.Representation.Archimedean.ComplexLinkedLanglandsQuotientDuality
import Langlands.Representation.Archimedean.InvariantInsertionHomotopy
import Mathlib.LinearAlgebra.Dual.Defs

/-! # The full-centre Wigner lemma for relative cochains -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Archimedean

open Langlands.Algebra.UniversalEnveloping
open ComplexLinkedLanglandsQuotientDuality (transpose tr tr_ι tr_mul tr_add tr_algebraMap
  bilin_envelopingAction)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "T" => TensorAlgebra ℂ L
local notation "E" => Module.End ℂ (V ⊗[ℂ] W)
local notation "F" => Module.End ℂ W

private theorem tr_tr (z : U) : tr (tr z) = z := by
  induction z using InfinitesimalCharacter.envInduction with
  | algebraMap c => rw [tr_algebraMap, tr_algebraMap]
  | ι x =>
    rw [tr_ι]
    have h (u : U) : tr (-u) = -tr u := by simp [tr]
    rw [h, tr_ι, neg_neg]
  | mul a b ha hb => rw [tr_mul, tr_mul, ha, hb]
  | add a b ha hb => rw [tr_add, tr_add, ha, hb]

/-- The principal anti-automorphism of the enveloping algebra preserves its centre. -/
theorem tr_mem_envelopingCenter {z : U} (hz : z ∈ Subalgebra.center ℂ U) :
    tr z ∈ Subalgebra.center ℂ U := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro u
  have h := congrArg tr (hz (tr u))
  rwa [tr_mul, tr_mul, tr_tr, eq_comm] at h

/-- A scalar action of the transpose of an enveloping element gives the same scalar action on
the contragredient. -/
theorem contragredient_scalar_of_tr_scalar (σ : L →ₗ⁅ℂ⁆ F) (z : U) (c : ℂ)
    (h : UniversalEnvelopingAlgebra.lift ℂ σ (tr z) = c • 1) :
    UniversalEnvelopingAlgebra.lift ℂ (contragredientLie σ) z = c • 1 := by
  ext f w
  have hpair := bilin_envelopingAction σ (contragredientLie σ) (Module.Dual.eval ℂ W)
    (fun x v g => by change (g (σ x v) + -g (σ x v)) = 0; exact add_neg_cancel _) z w f
  change (UniversalEnvelopingAlgebra.lift ℂ (contragredientLie σ) z f) w =
    f (UniversalEnvelopingAlgebra.lift ℂ σ (tr z) w) at hpair
  rw [h] at hpair
  simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using hpair

private theorem tr_scalar_of_contragredient_scalar [FiniteDimensional ℂ W]
    (σ : L →ₗ⁅ℂ⁆ F) (z : U) (c : ℂ)
    (h : UniversalEnvelopingAlgebra.lift ℂ (contragredientLie σ) z = c • 1) :
    UniversalEnvelopingAlgebra.lift ℂ σ (tr z) = c • 1 := by
  ext w
  apply (Module.evalEquiv ℂ W).injective
  ext f
  have hpair := bilin_envelopingAction σ (contragredientLie σ) (Module.Dual.eval ℂ W)
    (fun x v g => by change (g (σ x v) + -g (σ x v)) = 0; exact add_neg_cancel _) z w f
  change (UniversalEnvelopingAlgebra.lift ℂ (contragredientLie σ) z f) w =
    f (UniversalEnvelopingAlgebra.lift ℂ σ (tr z) w) at hpair
  rw [h] at hpair
  change f (UniversalEnvelopingAlgebra.lift ℂ σ (tr z) w) = f ((c • (1 : F)) w)
  simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using hpair.symm

private def leftTensor : Module.End ℂ V →ₐ[ℂ] E where
  toFun a := a.rTensor W
  map_zero' := by simp
  map_one' := LinearMap.rTensor_id W V
  map_add' := LinearMap.rTensor_add W
  map_mul' a b := LinearMap.rTensor_comp W a b
  commutes' c := by
    apply TensorProduct.ext'
    intro v w
    simp [Module.algebraMap_end_apply, TensorProduct.smul_tmul']

private def rightTensor : F →ₐ[ℂ] E where
  toFun b := b.lTensor V
  map_zero' := by simp
  map_one' := LinearMap.lTensor_id V W
  map_add' := LinearMap.lTensor_add V
  map_mul' a b := LinearMap.lTensor_comp V a b
  commutes' c := by
    apply TensorProduct.ext'
    intro v w
    simp [Module.algebraMap_end_apply, TensorProduct.tmul_smul]

private theorem leftTensor_commute_rightTensor (a : Module.End ℂ V) (b : F) :
    Commute (leftTensor (W := W) a) (rightTensor (V := V) b) := by
  change (a.rTensor W).comp (b.lTensor V) = (b.lTensor V).comp (a.rTensor W)
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

private theorem tensorConj (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (k : K) (a : Module.End ℂ V) (b : F) :
    (representationLinearEquiv (ρ.tprod τ) k).conjAlgEquiv ℂ (TensorProduct.map a b) =
      TensorProduct.map ((representationLinearEquiv ρ k).conjAlgEquiv ℂ a)
        ((representationLinearEquiv τ k).conjAlgEquiv ℂ b) := by
  let e := representationLinearEquiv (ρ.tprod τ) k
  have h (v : V) (w : W) : representationLinearEquiv (ρ.tprod τ) k (v ⊗ₜ[ℂ] w) =
      representationLinearEquiv ρ k v ⊗ₜ[ℂ] representationLinearEquiv τ k w := rfl
  apply LinearMap.ext
  intro t
  obtain ⟨s, rfl⟩ := e.surjective t
  rw [conjAlgEquiv_apply_image]
  induction s using TensorProduct.inductionOn with
  | tmul v w => simp only [e, TensorProduct.map_tmul, h, conjAlgEquiv_apply_image]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem representationConj_apply {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ν : Representation ℂ K X) (k : K) (a b : Module.End ℂ X)
    (h : ∀ x, ν k (a x) = b (ν k x)) :
    (representationLinearEquiv ν k).conjAlgEquiv ℂ a = b := by
  apply LinearMap.ext
  intro t
  obtain ⟨s, rfl⟩ := (representationLinearEquiv ν k).surjective t
  rw [conjAlgEquiv_apply_image]
  exact h s

/-- A central element fixed by the group adjoint action contracts relative cohomology if it
acts by distinct scalars on the first module and on the dual of the second module. -/
theorem subsingleton_tensorCohomology_of_ne_centralScalars
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ W]
    (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ F)
    (hρ : ∀ k x v, ρ k (π x v) = π (P.ad k x) (ρ k v))
    (hτ : ∀ k x w, τ k (σ x w) = σ (P.ad k x) (τ k w))
    (z : U) (hz : z ∈ Subalgebra.center ℂ U)
    (Ad : K → U →ₐ[ℂ] U)
    (hAd : ∀ k x, Ad k (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (P.ad k x)) (hFix : ∀ k, Ad k z = z)
    {a b : ℂ} (ha : UniversalEnvelopingAlgebra.lift ℂ π z = a • 1)
    (hb : UniversalEnvelopingAlgebra.lift ℂ (contragredientLie σ) z = b • 1)
    (hne : a ≠ b) (q : ℕ) : Subsingleton (P.tensorCohomology ρ π τ σ q) := by
  let e : F →ₐ[ℂ] E := rightTensor
  let l : Module.End ℂ V →ₐ[ℂ] E := leftTensor
  let D := lieTensorRepresentation π σ
  let c := l.toLinearMap.comp π.toLinearMap
  let d := -σ.toLinearMap
  let t := tensorSection z
  let s := insertionTensor c d e t
  have hcomm (u : Module.End ℂ V) (v : F) : Commute (l u) (e v) :=
    leftTensor_commute_rightTensor u v
  have hlieL (y : L) (u : Module.End ℂ V) : ⁅D y, l u⁆ = l ⁅π y, u⁆ := by
    change ⁅l (π y) + e (σ y), l u⁆ = _
    rw [add_lie, show ⁅e (σ y), l u⁆ = 0 from sub_eq_zero.mpr (hcomm u (σ y)).symm.eq, add_zero]
    exact (l.toLieHom.map_lie (π y) u).symm
  have hlieR (y : L) (v : F) : ⁅D y, e v⁆ = e ⁅σ y, v⁆ := by
    change ⁅l (π y) + e (σ y), e v⁆ = _
    rw [add_lie, show ⁅l (π y), e v⁆ = 0 from sub_eq_zero.mpr (hcomm (π y) v).eq, zero_add]
    exact (e.toLieHom.map_lie (σ y) v).symm
  have hAdj (y : L) : insertionAdjoint (LieAlgebra.ad ℂ L y) (D y) s = 0 := by
    change insertionAdjoint (LieAlgebra.ad ℂ L y) (D y)
      (insertionTensor c d e (tensorSection z)) = 0
    rw [insertionAdjoint_insertionTensor c d e (LieAlgebra.ad ℂ L y) (D y) (σ y) (by
          intro x
          change ⁅D y, l (π x)⁆ = l (π ⁅y, x⁆)
          rw [hlieL, π.map_lie]) (by
          intro x
          change ⁅σ y, -σ x⁆ = -σ ⁅y, x⁆
          rw [lie_neg, σ.map_lie]) (hlieR y), tensorDerivation_tensorSection_of_mem_center hz,
      map_zero]
  let g (k : K) := (representationLinearEquiv (ρ.tprod τ) k).conjAlgEquiv ℂ
  let j (k : K) := (representationLinearEquiv τ k).conjAlgEquiv ℂ
  have hgR (k : K) (v : F) : g k (e v) = e (j k v) := by
    change g k (TensorProduct.map (1 : Module.End ℂ V) v) = _
    rw [tensorConj, map_one]
    rfl
  have hgL (k : K) (u : Module.End ℂ V) :
      g k (l u) = l ((representationLinearEquiv ρ k).conjAlgEquiv ℂ u) := by
    change g k (TensorProduct.map u (1 : F)) = _
    rw [tensorConj, map_one]
    rfl
  have hGroup (k : K) : TensorProduct.map (P.ad k) (g k).toLinearMap s = s := by
    change TensorProduct.map (P.ad k) (g k).toAlgHom.toLinearMap
      (insertionTensor c d e (tensorSection z)) = s
    rw [map_insertionTensor c d e (P.ad k) (g k).toAlgHom (j k).toAlgHom (by
          intro x
          change g k (l (π x)) = l (π (P.ad k x))
          rw [hgL, representationConj_apply ρ k _ _ (hρ k x)]) (by
          intro x
          change j k (-σ x) = -σ (P.ad k x)
          rw [map_neg, representationConj_apply τ k _ _ (hτ k x)]) (hgR k),
      tensorMap_tensorSection (P.ad k) (Ad k) (hAd k), hFix k]
  let A : T →ₐ[ℂ] E := l.comp ((UniversalEnvelopingAlgebra.lift ℂ π).comp envelopingQuotient)
  let B : T →ₐ[ℂ] Fᵐᵒᵖ :=
    (AlgHom.op (UniversalEnvelopingAlgebra.lift ℂ σ)).comp (transpose.comp envelopingQuotient)
  have hA (x : L) : A (TensorAlgebra.ι ℂ x) = l (π x) := by
    simp only [A, AlgHom.comp_apply, envelopingQuotient_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
  have hB (x : L) : (B (TensorAlgebra.ι ℂ x)).unop = -σ x := by
    change UniversalEnvelopingAlgebra.lift ℂ σ (tr (envelopingQuotient (TensorAlgebra.ι ℂ x))) = _
    rw [envelopingQuotient_ι, tr_ι, map_neg, UniversalEnvelopingAlgebra.lift_ι_apply]
  have hA' : A.toLinearMap.comp (TensorAlgebra.ι ℂ) = c := LinearMap.ext hA
  have hB' : ((MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp B.toLinearMap).comp
      (TensorAlgebra.ι ℂ) = d := LinearMap.ext hB
  have hD : c - e.toLinearMap.comp d = D.toLinearMap := by
    apply LinearMap.ext
    intro x
    change l (π x) - e (-σ x) = l (π x) + e (σ x)
    rw [map_neg, sub_neg_eq_add]
  have hEval := insertionEvaluation_insertionTensor A B e (fun x v => by rw [hA]; exact hcomm _ _) t
  dsimp only at hEval
  rw [hA', hB', hD] at hEval
  have htA : A t = a • 1 := by
    change l (UniversalEnvelopingAlgebra.lift ℂ π (envelopingQuotient (tensorSection z))) = _
    rw [quotient_tensorSection, ha, map_smul, map_one]
  have htB : (B t).unop = b • 1 := by
    change UniversalEnvelopingAlgebra.lift ℂ σ (tr (envelopingQuotient (tensorSection z))) = _
    rw [quotient_tensorSection, tr_scalar_of_contragredient_scalar σ z b hb]
  rw [htA, htB, map_smul, map_one] at hEval
  exact subsingleton_cohomology_of_insertionEvaluation P (ρ.tprod τ) D s hAdj hGroup
    (sub_ne_zero.mpr hne) (hEval.trans (sub_smul a b (1 : E)).symm) q

end Langlands.Archimedean
