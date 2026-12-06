import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Descent of tangent vectors at regular twisted centralizers -/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}

set_option hygiene false in
local notation "F" => BaseField p
set_option hygiene false in
local notation "L" => D.extension.field.Carrier
local notation "P" R:max => (R ⊗[ℚ] A)
local notation "τ" => D.extension.frobenius.toAlgHom.restrictScalars ℚ

private def unitPart : D.ExtensionPoints →* P L where
  toFun g := g.1.1.val
  map_mul' _ _ := rfl
  map_one' := rfl

private theorem unitPart_twist (g : D.ExtensionPoints) :
    unitPart (D.twist g) = AlgebraInvolution.changeCoefficients τ (unitPart g) := rfl

private theorem changeCoefficients_frobenius_iterate (a : P L) :
    (AlgebraInvolution.changeCoefficients (A := A) τ : P L → P L)^[localDegree p θ nfun * j] a = a := by
  let φ := AlgebraInvolution.changeCoefficients (A := A) τ
  have htmul (l : ℕ) (s : L) (b : A) :
      (φ : P L → P L)^[l] (s ⊗ₜ[ℚ] b) = (τ : L → L)^[l] s ⊗ₜ[ℚ] b := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  change (φ : P L → P L)^[localDegree p θ nfun * j] a = a
  induction a using TensorProduct.inductionOn with
  | tmul s b =>
    rw [htmul]
    exact congrArg (fun t : L => t ⊗ₜ[ℚ] b) (extensionFrobenius_iterate D s)
  | add a b ha hb => rw [iterate_map_add φ, ha, hb]

private theorem unitPart_iteratedNorm_mul {ζ : D.ExtensionPoints} {a : P L}
    (ha : unitPart ζ * AlgebraInvolution.changeCoefficients τ a = a * unitPart ζ) (l : ℕ) :
    unitPart (iteratedNorm D.twist l ζ) *
      (AlgebraInvolution.changeCoefficients (A := A) τ : P L → P L)^[l] a =
        a * unitPart (iteratedNorm D.twist l ζ) := by
  let φ := AlgebraInvolution.changeCoefficients (A := A) τ
  have hint (k : ℕ) : (φ : P L → P L)^[k] (unitPart ζ) = unitPart (D.twist^[k] ζ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (unitPart_twist _).symm
  change _ * (φ : P L → P L)^[l] a = _
  induction l with
  | zero => simp [iteratedNorm]
  | succ l ih =>
    have hstep := congrArg (fun b : P L => (φ : P L → P L)^[l] b) ha
    change (φ : P L → P L)^[l] (unitPart ζ * φ a) =
      (φ : P L → P L)^[l] (a * unitPart ζ) at hstep
    rw [iterate_map_mul φ, iterate_map_mul φ, hint, ← Function.iterate_succ_apply] at hstep
    rw [iteratedNorm_succ, map_mul, mul_assoc, hstep, ← mul_assoc, ih, mul_assoc]

private theorem exactNorm_tangent_descends {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : P F) w).charpoly.Separable)
    {ζ : D.ExtensionPoints} (hN : D.norm ζ = D.extendPoints x)
    (hC : Commute ζ (D.extendPoints x)) {z : P L × L}
    (hz : IsCentralizerTangent τ ζ z) :
    ∃ a : P F × F, IsCentralizerTangent (AlgHom.id ℚ F) x a ∧
      (AlgebraInvolution.changeCoefficients D.extension.baseMap a.1, D.extension.baseMap a.2) = z := by
  let f := AlgebraInvolution.changeCoefficients (A := A) D.extension.baseMap
  obtain ⟨hρ, hδ, hmult⟩ := hz
  change unitPart ζ * AlgebraInvolution.changeCoefficients τ z.1 = z.1 * unitPart ζ at hδ
  have hcomm := unitPart_iteratedNorm_mul hδ (localDegree p θ nfun * j)
  rw [changeCoefficients_frobenius_iterate, ← norm_eq_iteratedNorm, hN] at hcomm
  have ha : Commute z.1 (f (x.1.1 : P F)) := hcomm.symm
  have hc : Commute (unitPart ζ) (f (x.1.1 : P F)) := hC.map unitPart
  have hbase : f = AlgebraInvolution.changeCoefficients (A := A)
      (IsScalarTower.toAlgHom ℚ F L) := by dsimp [f]; rw [baseMap_eq_toAlgHom]
  rw [hbase] at ha hc
  have haz := commute_of_commute_changeCoefficients c hx ha hc
  have hfixed : AlgebraInvolution.changeCoefficients τ z.1 = z.1 := by
    rw [haz.eq] at hδ
    have he := congrArg (fun a : P L => ((ζ.1.1⁻¹ : (P L)ˣ) : P L) * a) hδ
    change _ * (unitPart ζ * AlgebraInvolution.changeCoefficients τ z.1) =
      _ * (unitPart ζ * z.1) at he
    simpa only [← mul_assoc, show ((ζ.1.1⁻¹ : (P L)ˣ) : P L) * unitPart ζ = 1
      from Units.inv_mul _, one_mul] using he
  obtain ⟨a₂, ha₂⟩ := extensionFrobenius_fixed D _ hmult
  rw [AlgebraInvolution.changeCoefficients_eq_rTensor] at hfixed
  obtain ⟨a₁, ha₁⟩ := rTensor_mem_range_of_fixed D.extension.baseMap.toLinearMap (τ).toLinearMap
    (fun s hs => extensionFrobenius_fixed D s hs) z.1 hfixed
  have ha₁' : f a₁ = z.1 := by
    dsimp [f]
    rw [AlgebraInvolution.changeCoefficients_eq_rTensor]
    exact ha₁
  have ha₂' : D.extension.baseMap a₂ = z.2 := ha₂
  have hinj := AlgebraInvolution.changeCoefficients_injective (A := A)
    D.extension.baseMap.toRingHom.injective
  refine ⟨(a₁, a₂), (isCentralizerTangent_id_iff x _).2 ⟨?_, ?_⟩,
    Prod.ext ha₁' ha₂'⟩
  · apply hinj
    rw [map_add, AlgebraInvolution.changeCoefficients_involution, ha₁',
      AlgebraInvolution.changeCoefficients_scalar, ha₂']
    exact hρ
  · apply hinj
    rw [map_mul, map_mul, ha₁']
    exact hcomm

private def tangentConj {S : Type*} [Field S] [Algebra ℚ S]
    (h : σ.rationalInvolution.Points S) (z : P S × S) : P S × S :=
  (conjChangeCoefficients (AlgHom.id ℚ S) h z.1, z.2)

private theorem tangentConj_twisted {δ h : D.ExtensionPoints} {z : P L × L}
    (hz : IsCentralizerTangent τ δ z) :
    IsCentralizerTangent τ (h⁻¹ * δ * D.twist h) (tangentConj h⁻¹ z) := by
  let f := conjChangeCoefficients (AlgHom.id ℚ L) h⁻¹
  obtain ⟨hρ, hδ, hmult⟩ := hz
  refine ⟨?_, ?_, hmult⟩
  · change f z.1 + σ.rationalInvolution.baseChange _ (f z.1) = algebraMap _ _ (AlgHom.id ℚ L z.2)
    rw [conjChangeCoefficients_involution, ← map_add, hρ, conjChangeCoefficients_algebraMap]
  · let U : P L := h.1.1.val
    let Ui : P L := (h.1.1⁻¹ : (P L)ˣ).val
    let φ := AlgebraInvolution.changeCoefficients (A := A) τ
    let v := unitPart δ
    have hU : U * Ui = 1 := Units.mul_inv _
    have hφU : φ U * φ Ui = 1 := by rw [← map_mul, hU, map_one]
    change v * φ z.1 = z.1 * v at hδ
    change (Ui * v * φ U) * φ (Ui * AlgebraInvolution.changeCoefficients (AlgHom.id ℚ L) z.1 * U) =
      (Ui * AlgebraInvolution.changeCoefficients (AlgHom.id ℚ L) z.1 * U) * (Ui * v * φ U)
    rw [AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply, map_mul, map_mul]
    calc
      _ = Ui * v * (φ U * φ Ui) * φ z.1 * φ U := by simp only [mul_assoc]
      _ = Ui * (v * φ z.1) * φ U := by rw [hφU, mul_one, mul_assoc Ui]
      _ = Ui * (z.1 * v) * φ U := by rw [hδ]
      _ = Ui * z.1 * (U * Ui) * v * φ U := by rw [hU, mul_one, ← mul_assoc Ui]
      _ = _ := by simp only [mul_assoc]

private theorem splitTangent_injective (h : D.ExtensionPoints) :
    Function.Injective (splitTangent D h) := by
  intro a b hab
  have ha := congrArg Prod.fst hab
  have hb := congrArg Prod.snd hab
  change D.extension.baseMap a.2 = D.extension.baseMap b.2 at hb
  apply Prod.ext _ (D.extension.baseMap.toRingHom.injective hb)
  apply AlgebraInvolution.changeCoefficients_injective (A := A)
    D.extension.baseMap.toRingHom.injective
  change conjChangeCoefficients D.extension.baseMap h a.1 =
    conjChangeCoefficients D.extension.baseMap h b.1 at ha
  simp only [conjChangeCoefficients_apply] at ha
  have he := congrArg (fun t : P L => ((h.1.1⁻¹ : (P L)ˣ) : P L) * t * (h.1.1 : P L)) ha
  simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using he

/-- For a regular norm, extension and conjugation carry an ordinary tangent basis to
a basis of the twisted tangent space. -/
theorem isCentralizerTangentBasis_splitTangent {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : P F) w).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x))
    {d : ℕ} {b : Fin d → P F × F}
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F) x b) :
    IsCentralizerTangentBasis (p := p) τ δ (fun i => splitTangent D h (b i)) := by
  refine ⟨fun i => isCentralizerTangent_splitTangent hx hC (hb.1 i), ?_⟩
  intro z hz
  obtain ⟨a, ha, he⟩ := exactNorm_tangent_descends hx hN hC (tangentConj_twisted (h := h) hz)
  have hza : z = splitTangent D h a := by
    rw [splitTangent_apply]
    have h₁ := congrArg Prod.fst he
    have h₂ : D.extension.baseMap a.2 = z.2 := congrArg Prod.snd he
    refine Prod.ext ?_ h₂.symm
    change AlgebraInvolution.changeCoefficients D.extension.baseMap a.1 =
      conjChangeCoefficients (AlgHom.id ℚ L) h⁻¹ z.1 at h₁
    rw [conjChangeCoefficients_apply, h₁, conjChangeCoefficients_apply,
      AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
    change z.1 = (h.1.1 : P L) * (((h.1.1⁻¹ : (P L)ˣ) : P L) * z.1 * (h.1.1 : P L)) *
      ((h.1.1⁻¹ : (P L)ˣ) : P L)
    simp only [mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one]
  obtain ⟨coeff, hcoeff, huniq⟩ := hb.2 a ha
  have hsum (t : Fin d → F) : splitTangent D h (∑ i, t i • b i) =
      ∑ i, t i • splitTangent D h (b i) := by simp
  refine ⟨coeff, ?_, ?_⟩
  · change z = ∑ i, coeff i • splitTangent D h (b i)
    rw [← hsum, ← hcoeff, hza]
  intro t ht
  apply huniq
  apply splitTangent_injective h
  rw [hsum, ← hza]
  exact ht

end Langlands.Shimura.KottwitzLocal
