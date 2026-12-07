import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Shimura.Unitary.HarrisUnitaryPair
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction

/-! # Conjugation of the Harris unitary group by a similitude

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.HarishChandraPair

variable {K : Type*} [Group K] [TopologicalSpace K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K L}

/-- Twisting a `(𝔤, K)`-module by a continuous endomorphism `α` of `K` and a Lie endomorphism
`β` of `𝔤` that are compatible with the adjoint action and with tangent curves gives a
`(𝔤, K)`-module. -/
theorem IsGKModule.comp_automorphism {ρ : Representation ℂ K V}
    {ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V} (h : P.IsGKModule ρ ξ) (α : K →* K) (hα : Continuous α)
    (β : L →ₗ⁅ℂ⁆ L) (hβ : ∀ (k : K) (X : L), β (P.ad k X) = P.ad (α k) (β X))
    (htan : ∀ (γ : ℝ → K) (X : L), P.IsTangent γ X → P.IsTangent (fun t => α (γ t)) (β X)) :
    P.IsGKModule (ρ.comp α) (ξ.comp β) := by
  obtain ⟨hfin, hcont, hderiv, hcov⟩ := h
  refine ⟨fun v => ?_, fun v ℓ => (hcont v ℓ).comp hα, fun γ X hγ v ℓ =>
    hderiv _ _ (htan γ X hγ) v ℓ, fun k X v => ?_⟩
  · have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hfin v
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan ρ v)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ (α k) v
  · change ρ (α k) (ξ (β X) v) = ξ (β (P.ad k X)) (ρ (α k) v)
    rw [hβ]
    exact hcov _ _ _

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura

open Langlands.Archimedean

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "Mn" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mn)
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "U" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "MU" => (I → Matrix (Fin n) (Fin n) ℂ)ˣ
local notation "𝔲U" => (HarrisUnitaryLieAlgebra n I)ˣ

section Conjugation

variable (s : (harrisArchimedeanInvolution n I d).similitudes)

/-- Conjugation by a similitude preserves the unitary group: the unitary group is the kernel
of the multiplier. -/
theorem similitude_conj_mem_unitary {u : MU} (hu : u ∈ (σm).unitary) :
    s.val.1 * u * s.val.1⁻¹ ∈ (σm).unitary := by
  let k : (σm).multiplier.ker := (σm).unitaryEquivKernel ⟨u, hu⟩
  have hk : s * k.val * s⁻¹ ∈ (σm).multiplier.ker :=
    (MonoidHom.normal_ker _).conj_mem _ k.property s
  exact ((σm).unitaryEquivKernel.symm ⟨_, hk⟩).property

theorem similitude_inv_conj_mem_unitary {u : MU} (hu : u ∈ (σm).unitary) :
    s.val.1⁻¹ * u * s.val.1 ∈ (σm).unitary := by
  have := similitude_conj_mem_unitary s⁻¹ hu
  simpa only [Subgroup.coe_inv, Prod.fst_inv, inv_inv] using this

/-- Conjugation `u ↦ s u s⁻¹` of the unitary group by a similitude `s`. -/
def harrisUnitaryConj : U ≃ₜ* U where
  toFun u := ⟨s.val.1 * u.val * s.val.1⁻¹, similitude_conj_mem_unitary s u.property⟩
  invFun u := ⟨s.val.1⁻¹ * u.val * s.val.1, similitude_inv_conj_mem_unitary s u.property⟩
  left_inv u := Subtype.ext (by
    change s.val.1⁻¹ * (s.val.1 * u.val * s.val.1⁻¹) * s.val.1 = u.val
    group)
  right_inv u := Subtype.ext (by
    change s.val.1 * (s.val.1⁻¹ * u.val * s.val.1) * s.val.1⁻¹ = u.val
    group)
  map_mul' u v := Subtype.ext (by
    change s.val.1 * (u.val * v.val) * s.val.1⁻¹ =
      s.val.1 * u.val * s.val.1⁻¹ * (s.val.1 * v.val * s.val.1⁻¹)
    group)
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem coe_harrisUnitaryConj (u : U) :
    ((harrisUnitaryConj s u : U) : MU) = s.val.1 * u.val * s.val.1⁻¹ :=
  rfl

/-- The differential of `harrisUnitaryConj s`: conjugation by `s` on `∏ 𝔤𝔩_n(ℂ)`. -/
def harrisUnitaryLieConj : 𝔲 →ₗ⁅ℂ⁆ 𝔲 :=
  ComplexGenericLarge.conjLieB (B := 𝔲) s.val.1

theorem matrices_harrisUnitaryLieConj (X : 𝔲) (i : I) :
    (harrisUnitaryLieConj s X).matrices i =
      (s.val.1 : M) i * X.matrices i * ((s.val.1⁻¹ : MU) : M) i :=
  rfl

/-- Entrywise derivatives of a matrix curve give entrywise derivatives of its two-sided
products with fixed matrices. -/
private theorem hasDerivAt_mul_mul_entry (A C : Mn) {f : ℝ → Mn} {f' : Mn}
    (hf : ∀ a b, HasDerivAt (fun t => f t a b) (f' a b) 0) (a b : Fin n) :
    HasDerivAt (fun t => (A * f t * C) a b) ((A * f' * C) a b) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun q _ =>
    (HasDerivAt.fun_sum fun p _ => (hf p q).const_mul (A a p)).mul_const (C q b)

/-- Conjugation by `s` carries tangent curves to tangent curves. -/
theorem isHarrisUnitaryTangent_harrisUnitaryConj {γ : ℝ → U} {Y : 𝔲}
    (h : IsHarrisUnitaryTangent γ Y) :
    IsHarrisUnitaryTangent (fun t => harrisUnitaryConj s (γ t)) (harrisUnitaryLieConj s Y) := by
  refine ⟨?_, fun i a b => ?_⟩
  · change harrisUnitaryConj s (γ 0) = 1
    rw [h.1, map_one]
  · exact hasDerivAt_mul_mul_entry ((s.val.1 : M) i) (((s.val.1⁻¹ : MU) : M) i)
      (fun a b => h.2 i a b) a b

/-- The differential of the conjugation intertwines the adjoint actions. -/
theorem harrisUnitaryLieConj_adjoint (g : U) (X : 𝔲) :
    harrisUnitaryLieConj s (HarrisUnitaryGroup.adjoint n I d g X) =
      HarrisUnitaryGroup.adjoint n I d (harrisUnitaryConj s g) (harrisUnitaryLieConj s X) := by
  let S : 𝔲U := s.val.1
  let Gu : 𝔲U := g.val
  change (S : 𝔲) * ((Gu : 𝔲) * X * ((Gu⁻¹ : 𝔲U) : 𝔲)) * ((S⁻¹ : 𝔲U) : 𝔲) =
    ((S * Gu * S⁻¹ : 𝔲U) : 𝔲) * ((S : 𝔲) * X * ((S⁻¹ : 𝔲U) : 𝔲)) *
      (((S * Gu * S⁻¹)⁻¹ : 𝔲U) : 𝔲)
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

variable {s}

/-- If every coordinate of `s` is a unitary matrix, conjugation by `s` preserves the compact
subgroup. -/
theorem harrisUnitaryConj_mem_compact (hs : ∀ i, (s.val.1 : M) i * star ((s.val.1 : M) i) = 1)
    {k : U} (hk : k ∈ Kc) : harrisUnitaryConj s k ∈ Kc := by
  have hinv (i : I) : ((s.val.1⁻¹ : MU) : M) i = star ((s.val.1 : M) i) := by
    have h1 : (s.val.1 : M) i * ((s.val.1⁻¹ : MU) : M) i = 1 :=
      congrFun (Units.mul_inv s.val.1) i
    calc ((s.val.1⁻¹ : MU) : M) i
        = (star ((s.val.1 : M) i) * (s.val.1 : M) i) * ((s.val.1⁻¹ : MU) : M) i := by
          rw [mul_eq_one_comm.mp (hs i), one_mul]
      _ = star ((s.val.1 : M) i) := by rw [mul_assoc, h1, mul_one]
  rw [mem_harrisUnitaryCompact_iff] at hk ⊢
  intro i
  change (s.val.1 : M) i * k.val.val i * ((s.val.1⁻¹ : MU) : M) i *
    star ((s.val.1 : M) i * k.val.val i * ((s.val.1⁻¹ : MU) : M) i) = 1
  rw [hinv, star_mul, star_mul, star_star]
  calc _ = (s.val.1 : M) i * k.val.val i * (star ((s.val.1 : M) i) * (s.val.1 : M) i) *
          star (k.val.val i) * star ((s.val.1 : M) i) := by
        simp only [mul_assoc]
    _ = 1 := by
        rw [mul_eq_one_comm.mp (hs i), mul_one, mul_assoc ((s.val.1 : M) i), hk i, mul_one,
          hs i]

variable (s)

/-- The restriction of `harrisUnitaryConj s` to the compact subgroup. -/
def harrisUnitaryCompactConj (hs : ∀ i, (s.val.1 : M) i * star ((s.val.1 : M) i) = 1) :
    Kc →* Kc where
  toFun k := ⟨harrisUnitaryConj s k, harrisUnitaryConj_mem_compact hs k.property⟩
  map_one' := Subtype.ext (map_one (harrisUnitaryConj s))
  map_mul' k l := Subtype.ext (map_mul (harrisUnitaryConj s) k.val l.val)

theorem continuous_harrisUnitaryCompactConj
    (hs : ∀ i, (s.val.1 : M) i * star ((s.val.1 : M) i) = 1) :
    Continuous (harrisUnitaryCompactConj s hs) :=
  ((harrisUnitaryConj s).continuous.comp continuous_subtype_val).subtype_mk _

/-- Twisting a Harish-Chandra module of the stabilizer pair by the conjugation by `s` gives a
Harish-Chandra module. -/
theorem isGKModule_comp_harrisUnitaryConj
    (hs : ∀ i, (s.val.1 : M) i * star ((s.val.1 : M) i) = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Kc V}
    {ξ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V} (h : (harrisUnitaryStabilizerPair n I d).IsGKModule ρ ξ) :
    (harrisUnitaryStabilizerPair n I d).IsGKModule
      (ρ.comp (harrisUnitaryCompactConj s hs)) (ξ.comp (harrisUnitaryLieConj s)) :=
  h.comp_automorphism (harrisUnitaryCompactConj s hs) (continuous_harrisUnitaryCompactConj s hs)
    (harrisUnitaryLieConj s) (fun k X => harrisUnitaryLieConj_adjoint s k.val X)
    (fun γ _ hγ => isHarrisUnitaryTangent_harrisUnitaryConj s
      (γ := fun t => ((γ t : Kc) : U)) hγ)

end Conjugation

section Exchange

/-- The coordinate exchange matrix `!![0, 1; 1, 0]`. -/
def harrisExchangeMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem harrisExchangeMatrix_mul_self : harrisExchangeMatrix * harrisExchangeMatrix = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [harrisExchangeMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The exchange matrix is unitary. -/
theorem harrisExchangeMatrix_mul_star :
    harrisExchangeMatrix * star harrisExchangeMatrix = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [harrisExchangeMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- The exchange matrix is a similitude of multiplier `-1` for the signature `(1,1)`
involution. -/
theorem harrisExchangeMatrix_similitude :
    harrisExchangeMatrix * signatureAdjoint 2 1 harrisExchangeMatrix =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (-1) := by
  change harrisExchangeMatrix * (signatureMatrix 2 1 * harrisExchangeMatrix.conjTranspose *
    signatureMatrix 2 1) = _
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [harrisExchangeMatrix, signatureMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply]

/-- The exchange matrix at every place, as a unit of `∏_I M₂(ℂ)`. -/
def harrisExchangeUnit (J : Type*) : (J → Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val _ := harrisExchangeMatrix
  inv _ := harrisExchangeMatrix
  val_inv := funext fun _ => harrisExchangeMatrix_mul_self
  inv_val := funext fun _ => harrisExchangeMatrix_mul_self

/-- When `d` is the only place, the exchange matrix at every place is a similitude of
multiplier `-1` for `harrisArchimedeanInvolution 2 I d`, whose signature is `(1,1)` at `d`. -/
def harrisExchangeSimilitude (hplace : ∀ i : I, i = d) :
    (harrisArchimedeanInvolution 2 I d).similitudes :=
  ⟨(harrisExchangeUnit I, -1), by
    rw [AlgebraInvolution.mem_similitudes_iff]
    funext i
    have hi : (if i = d then 2 - 1 else 2) = 1 := by simp [hplace i]
    change harrisExchangeMatrix * signatureAdjoint 2 (if i = d then 2 - 1 else 2)
      harrisExchangeMatrix = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) ((-1 : ℝˣ) : ℝ)
    rw [hi, Units.val_neg, Units.val_one]
    exact harrisExchangeMatrix_similitude⟩

theorem harrisExchangeSimilitude_apply (hplace : ∀ i : I, i = d) (i : I) :
    ((harrisExchangeSimilitude hplace).val.1 : I → Matrix (Fin 2) (Fin 2) ℂ) i =
      harrisExchangeMatrix :=
  rfl

/-- The coordinates of the exchange similitude are unitary matrices. -/
theorem harrisExchangeSimilitude_mul_star (hplace : ∀ i : I, i = d) (i : I) :
    ((harrisExchangeSimilitude hplace).val.1 : I → Matrix (Fin 2) (Fin 2) ℂ) i *
      star (((harrisExchangeSimilitude hplace).val.1 : I → Matrix (Fin 2) (Fin 2) ℂ) i) = 1 :=
  harrisExchangeMatrix_mul_star

/-- Conjugation by the exchange similitude is an involution of the unitary group. -/
theorem harrisUnitaryConj_harrisExchangeSimilitude_involutive (hplace : ∀ i : I, i = d)
    (u : HarrisUnitaryGroup 2 I d) :
    harrisUnitaryConj (harrisExchangeSimilitude hplace)
      (harrisUnitaryConj (harrisExchangeSimilitude hplace) u) = u :=
  Subtype.ext (Units.ext (funext fun i => by
    change harrisExchangeMatrix * (harrisExchangeMatrix *
      (u.val : I → Matrix (Fin 2) (Fin 2) ℂ) i * harrisExchangeMatrix) * harrisExchangeMatrix =
        (u.val : I → Matrix (Fin 2) (Fin 2) ℂ) i
    rw [← mul_assoc, ← mul_assoc, harrisExchangeMatrix_mul_self, one_mul, mul_assoc,
      harrisExchangeMatrix_mul_self, mul_one]))

end Exchange

end Langlands.Shimura
