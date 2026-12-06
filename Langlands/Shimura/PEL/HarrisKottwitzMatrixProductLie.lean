import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductHilbert
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! # The Lie algebra action on the product realization -/

noncomputable section

open Langlands.Archimedean
open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Shimura.KottwitzReal

universe u h

section TensorLie

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {m : ℕ}

/-- The operator `1 ⊗ a + b ⊗ 1` on `m`-tuples of vectors. -/
def matrixTensorLieOperator (a : Module.End ℂ V) (b : Matrix (Fin m) (Fin m) ℂ) :
    Module.End ℂ (Fin m → V) where
  toFun f i := a (f i) + ∑ l, b i l • f l
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, map_smul, smul_add, Finset.smul_sum, RingHom.id_apply]
    congr 1
    exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

theorem matrixTensorLieOperator_apply (a : Module.End ℂ V) (b : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin m → V) (i : Fin m) :
    matrixTensorLieOperator a b f i = a (f i) + ∑ l, b i l • f l :=
  rfl

theorem sum_matrix_mul_smul (P Q : Matrix (Fin m) (Fin m) ℂ) (f : Fin m → V) (i : Fin m) :
    ∑ l, (P * Q) i l • f l = ∑ j, P i j • ∑ l, Q j l • f l := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The Lie algebra action `Y ↦ 1 ⊗ A(Y) + B(Y) ⊗ 1` on `m`-tuples, for a Lie action `A`
on `V` and a matrix Lie action `B`. -/
def matrixTensorLie (A : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (B : 𝔤 →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ) :
    𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (Fin m → V) where
  toFun Y := matrixTensorLieOperator (A Y) (B Y)
  map_add' Y Z := by
    apply LinearMap.ext
    intro f
    funext i
    simp only [matrixTensorLieOperator_apply, LinearMap.add_apply, Pi.add_apply, map_add,
      Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c Y := by
    apply LinearMap.ext
    intro f
    funext i
    simp only [matrixTensorLieOperator_apply, LinearMap.smul_apply, Pi.smul_apply,
      map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum,
      RingHom.id_apply]
  map_lie' {Y Z} := by
    apply LinearMap.ext
    intro f
    funext i
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Pi.sub_apply, matrixTensorLieOperator_apply, Matrix.sub_apply,
      sub_smul, Finset.sum_sub_distrib, sum_matrix_mul_smul, map_add, map_sum, map_smul,
      smul_add, Finset.sum_add_distrib]
    abel

theorem matrixTensorLie_apply (A : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (B : 𝔤 →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ) (Y : 𝔤) (f : Fin m → V) (i : Fin m) :
    matrixTensorLie A B Y f i = A Y (f i) + ∑ l, B Y i l • f l :=
  rfl

end TensorLie

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "U₁" => ↥(HarrisUnitaryGroup n Unit ())
local notation "K" => harrisUnitaryCompact n I d
local notation "K₁" => harrisUnitaryCompact n Unit ()
local notation "J" => harrisMatrixCompactComplement n d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "L₁" => HarrisUnitaryLieAlgebra n Unit
local notation "P" => harrisUnitaryStabilizerPair n I d
local notation "P₁" => harrisUnitaryStabilizerPair n Unit ()
local notation "pr" => (harrisFactorProjection n d : U →* U₁)
local notation "prL" => (harrisFactorLieProjection n d : L →ₗ⁅ℂ⁆ L₁)
local notation "e" => harrisMatrixUnitaryProductEquiv n d

theorem harrisMatrixUnitaryProductEquiv_symm_fst (g : U) : ((e).symm g).1 = pr g :=
  rfl

/-- The distinguished component of the compact subgroup. -/
def harrisMatrixCompactFactorProjection : K →* K₁ :=
  ((pr).comp (K).subtype).codRestrict K₁ fun k =>
    harrisMatrixUnitaryProductEquiv_symm_fst_mem n d k.val k.property

/-- The compact-complement component of the compact subgroup. -/
def harrisMatrixCompactComplementProjection : K →* J :=
  (MonoidHom.snd _ _).comp ((e).symm.toMulEquiv.toMonoidHom.comp (K).subtype)

theorem continuous_harrisMatrixCompactFactorProjection :
    Continuous (harrisMatrixCompactFactorProjection n d) :=
  (continuous_fst.comp ((e).symm.continuous.comp continuous_subtype_val)).subtype_mk _

theorem continuous_harrisMatrixCompactComplementProjection :
    Continuous (harrisMatrixCompactComplementProjection n d) :=
  continuous_snd.comp ((e).symm.continuous.comp continuous_subtype_val)

theorem harrisMatrixProjection_tangent {γ : ℝ → U} {X : L} (hγ : IsHarrisUnitaryTangent γ X) :
    IsHarrisUnitaryTangent (fun t => pr (γ t)) (prL X) := by
  refine ⟨(congrArg (pr) hγ.1).trans (map_one (pr)), fun _ a b => ?_⟩
  exact hγ.2 d a b

theorem harrisMatrixProjection_realForm {Y : L} (hY : Y ∈ harrisUnitaryRealForm n I d) :
    prL Y ∈ harrisUnitaryRealForm n Unit () := by
  change Y.matrices + harrisArchimedeanInvolution n I d Y.matrices = 0 at hY
  change (prL Y).matrices + harrisArchimedeanInvolution n Unit () (prL Y).matrices = 0
  funext u
  have h := congrFun hY d
  change Y.matrices d + signatureAdjoint n (if d = d then n - 1 else n) (Y.matrices d) = 0 at h
  change Y.matrices d + signatureAdjoint n (if u = () then n - 1 else n) (Y.matrices d) = 0
  simpa using h

theorem harrisMatrixProjection_exp (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (t : ℝ) :
    pr (harrisUnitaryExpCurve Y hY t) =
      harrisUnitaryExpCurve (prL Y) (harrisMatrixProjection_realForm n d hY) t := by
  apply Subtype.ext
  apply Units.ext
  funext u
  change NormedSpace.exp (t • Y.matrices d) = NormedSpace.exp (t • (prL Y).matrices u)
  rfl

theorem harrisMatrixProjection_ad (k : K) (X : L) :
    prL ((P).ad k X) = (P₁).ad (harrisMatrixCompactFactorProjection n d k) (prL X) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext u
  change k.val.val.val d * X.matrices d * (k⁻¹).val.val.val d =
    (pr k.val).val.val () * X.matrices d * ((pr k.val)⁻¹).val.val ()
  rw [← map_inv]
  rfl

variable (R : HarrisMatrixRealRepresentation.{0,h} n Unit ()) {m : ℕ}
  (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
  (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ)

local notation "H" => PiLp 2 (fun _ : Fin m => R.Space)
local notation "κ" => harrisMatrixCompactAction n I d (harrisMatrixProductAction n d R τ)
local notation "κ₁" => harrisMatrixCompactAction n Unit () R.action
local notation "Hfin" => (FiniteVectors.subrepresentation κ).toSubmodule
local notation "Vfin" => (FiniteVectors.subrepresentation κ₁).toSubmodule
local notation "ρ" => FiniteVectors.representation κ
local notation "ρ₁" => FiniteVectors.representation κ₁
local notation "cF" => harrisMatrixCompactFactorProjection n d
local notation "cS" => harrisMatrixCompactComplementProjection n d

/-- Compact-finite vectors of the product realization as tuples of compact-finite vectors of
the distinguished realization. -/
def harrisMatrixProductFiniteEquiv : Hfin ≃ₗ[ℂ] (Fin m → Vfin) where
  toFun x i := ⟨(x : H) i, (isFiniteVector_harrisMatrixProduct_iff n d R τ x).mp x.property i⟩
  invFun f := ⟨WithLp.toLp 2 fun i => (f i : R.Space),
    (isFiniteVector_harrisMatrixProduct_iff n d R τ _).mpr fun i => (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

local notation "Φ" => harrisMatrixProductFiniteEquiv n d R τ

theorem harrisMatrixProductFiniteEquiv_coe (x : Hfin) (i : Fin m) :
    (Φ x i : R.Space) = (x : H) i :=
  rfl

theorem harrisMatrixProductFinite_coord_action (k : K) (x : Hfin) (i : Fin m) :
    Φ (ρ k x) i = ∑ l, τ (cS k) i l • ρ₁ (cF k) (Φ x l) := by
  apply Subtype.ext
  change harrisMatrixProductAction n d R τ k.val (x : H) i = _
  rw [harrisMatrixProductAction_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  rfl

/-- The Lie algebra of the signature unitary group acts on the compact-finite vectors of the
product realization by `1 ⊗ R(Y_d) + dτ(Y) ⊗ 1`. -/
def harrisMatrixProductLie : L →ₗ⁅ℂ⁆ Module.End ℂ Hfin :=
  ((Φ).symm.lieConj).toLieHom.comp (matrixTensorLie (R.lie.comp prL) dτ)

local notation "π" => harrisMatrixProductLie n d R τ dτ

theorem harrisMatrixProductFinite_coord_lie (Y : L) (x : Hfin) (i : Fin m) :
    Φ (π Y x) i = R.lie (prL Y) (Φ x i) + ∑ l, dτ Y i l • Φ x l := by
  change Φ ((Φ).symm (matrixTensorLie (R.lie.comp prL) dτ Y (Φ x))) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The product Lie action satisfies the Harish-Chandra pair axioms and differentiates the
group action along real-form exponentials, when `dτ` differentiates `τ` along tangent curves
and is equivariant for the adjoint action. -/
def HarrisMatrixProductLieStatement : Prop :=
  Continuous τ →
  (∀ (γ : ℝ → U) (X : L), IsHarrisUnitaryTangent γ X → ∀ i l,
    HasDerivAt (fun t => τ ((e).symm (γ t)).2 i l) (dτ X i l) 0) →
  (∀ (k : K) (X : L), τ ((e).symm k.val).2 * dτ X = dτ ((P).ad k X) * τ ((e).symm k.val).2) →
  (P).IsGKModule ρ π ∧
    ∀ (Y : L) (hY : Y ∈ harrisUnitaryRealForm n I d) (x : Hfin),
      HasDerivAt (fun t : ℝ => harrisMatrixProductAction n d R τ (harrisUnitaryExpCurve Y hY t)
        (x : H)) (π Y x : H) 0

theorem harrisMatrixProductLie_statement : HarrisMatrixProductLieStatement n d R τ dτ := by
  intro hτc hτd hτad
  let ell (ℓ : Hfin →ₗ[ℂ] ℂ) (i : Fin m) : Vfin →ₗ[ℂ] ℂ :=
    (ℓ.comp (Φ).symm.toLinearMap).comp (LinearMap.single ℂ (fun _ : Fin m => Vfin) i)
  have split (ℓ : Hfin →ₗ[ℂ] ℂ) (x : Hfin) : ℓ x = ∑ i, ell ℓ i (Φ x i) := by
    change ℓ x = ∑ i, ℓ ((Φ).symm (Pi.single i (Φ x i)))
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
  refine ⟨⟨isFiniteVector_continuousFinite, ?_, ?_, ?_⟩, ?_⟩
  · intro x ℓ
    simp_rw [split ℓ (ρ _ x), harrisMatrixProductFinite_coord_action, map_sum, map_smul,
      smul_eq_mul]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      Continuous.mul ?_ ?_
    · exact (continuous_apply l).comp ((continuous_apply i).comp
        (hτc.comp (continuous_harrisMatrixCompactComplementProjection n d)))
    · exact (R.isGKModule.2.1 (Φ x l) (ell ℓ i)).comp
        (continuous_harrisMatrixCompactFactorProjection n d)
  · intro γ X hγ x ℓ
    have hγ' : IsHarrisUnitaryTangent (fun t => (γ t).val) X := hγ
    have hγ0 : γ 0 = 1 := Subtype.ext hγ'.1
    have htan : (P₁).IsTangent (fun t => cF (γ t)) (prL X) :=
      harrisMatrixProjection_tangent n d hγ'
    simp_rw [split ℓ (ρ _ x), harrisMatrixProductFinite_coord_action, split ℓ (π X x),
      harrisMatrixProductFinite_coord_lie, map_sum, map_add, map_smul, smul_eq_mul]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hterm (l : Fin m) := (hτd _ X hγ' i l).mul
      (R.isGKModule.2.2.1 _ (prL X) htan (Φ x l) (ell ℓ i))
    refine (HasDerivAt.fun_sum fun l _ => hterm l).congr_deriv ?_
    change ∑ l, (dτ X i l * ell ℓ i (ρ₁ (cF (γ 0)) (Φ x l)) +
        τ (cS (γ 0)) i l * ell ℓ i (R.lie (prL X) (Φ x l))) = _
    rw [hγ0, map_one, map_one, map_one, Finset.sum_add_distrib, add_comm]
    simp [Matrix.one_apply]
  · intro k X x
    apply (Φ).injective
    funext i
    rw [harrisMatrixProductFinite_coord_action, harrisMatrixProductFinite_coord_lie,
      harrisMatrixProductFinite_coord_action, harrisMatrixProjection_ad]
    simp_rw [harrisMatrixProductFinite_coord_lie, harrisMatrixProductFinite_coord_action, map_add,
      map_sum, map_smul, smul_add, Finset.sum_add_distrib]
    have hR (w : Vfin) : ρ₁ (cF k) (R.lie (prL X) w) =
        R.lie ((P₁).ad (cF k) (prL X)) (ρ₁ (cF k) w) :=
      R.isGKModule.2.2.2 _ _ _
    simp_rw [hR]
    congr 1
    have h1 := sum_matrix_mul_smul (τ (cS k)) (dτ X) (fun j => ρ₁ (cF k) (Φ x j)) i
    have h2 := sum_matrix_mul_smul (dτ ((P).ad k X)) (τ (cS k)) (fun j => ρ₁ (cF k) (Φ x j)) i
    have h3 : τ (cS k) * dτ X = dτ ((P).ad k X) * τ (cS k) := hτad k X
    rw [← h1, h3, h2]
  · intro Y hY x
    let γ := harrisUnitaryExpCurve Y hY
    have hγ : IsHarrisUnitaryTangent γ Y := isHarrisUnitaryTangent_expCurve Y hY
    have hγ0 : γ 0 = 1 := hγ.1
    have hR (l : Fin m) : HasDerivAt (fun t => R.action (pr (γ t)) ((x : H) l))
        (R.lie (prL Y) (Φ x l) : R.Space) 0 := by
      have h := R.differentiates (prL Y) (harrisMatrixProjection_realForm n d hY) (Φ x l)
      simp_rw [← harrisMatrixProjection_exp n d Y hY] at h
      exact h
    have hcoord (i : Fin m) := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
      (hτd γ Y hγ i l).smul (hR l)
    have hG := hasDerivAt_pi.mpr hcoord
    have hL := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt (0 : ℝ) hG
    have hfun : (fun t : ℝ => harrisMatrixProductAction n d R τ (γ t) (x : H)) =
        (WithLp.toLp 2 ∘ fun t i => ∑ l, τ ((e).symm (γ t)).2 i l •
          R.action (pr (γ t)) ((x : H) l)) := by
      funext t
      ext i
      exact harrisMatrixProductAction_apply n d R τ (γ t) (x : H) i
    change HasDerivAt (fun t : ℝ => harrisMatrixProductAction n d R τ (γ t) (x : H)) _ 0
    rw [hfun]
    refine hL.congr_deriv ?_
    ext i
    change ∑ l, (τ ((e).symm (γ 0)).2 i l • (R.lie (prL Y) (Φ x l) : R.Space) +
        dτ Y i l • R.action (pr (γ 0)) ((x : H) l)) = ((π Y x : Hfin) : H) i
    rw [← harrisMatrixProductFiniteEquiv_coe, harrisMatrixProductFinite_coord_lie, hγ0,
      map_one, map_one, Prod.snd_one, map_one, Finset.sum_add_distrib]
    simp [Matrix.one_apply,
      harrisMatrixProductFiniteEquiv_coe]

end Langlands.Shimura.KottwitzReal
