import Langlands.Representation.Shahidi.MirabolicQuotientPairing
import Langlands.Representation.Shahidi.ReflectedKirillovForms
import Langlands.Representation.Unitary.AdmissibleFormUniqueness

/-! # The smaller quotient measure for the Kirillov pairing -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker

universe uF uV

section QuotientCoordinates

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] (n : ℕ)

/-- Project the standard mirabolic quotient to its Levi and reflect
to the lower-right group used in the Kirillov pairing. -/
def reflectedKirillovQuotient :
    LeftQuotient (Mirabolic.upperUnipotent n F) ≃ₜ KirillovQuotient n F :=
  MirabolicQuotient.quotientHomeomorph.trans (quotientReflectionHomeomorph n F)

theorem reflectedKirillovQuotient_levi (g : GeneralLinear n F) :
    reflectedKirillovQuotient n (Quotient.mk _ (Mirabolic.levi g)) =
      Quotient.mk _ (quotientReflection n F g) := by
  change Quotient.mk _ (quotientReflection n F (Mirabolic.projection (Mirabolic.levi g))) = _
  rw [Mirabolic.projection_levi]

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem reflectedMirabolicLevi (g : GeneralLinear n F) :
    quotientReflection (n + 1) F (Mirabolic.levi g).val =
      kirillovInclusion n (quotientReflection n F g) := by
  have he : (Mirabolic.levi g).val = Bruhat.insert (Fin.last n) g := by
    apply Units.ext
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rw [Mirabolic.levi_bottom, ite_eq_left rfl, Bruhat.insert_p_p]
    · rename_i j
      rw [Mirabolic.levi_bottom, ite_eq_right (Fin.castSucc_ne_last j)]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_p_succAbove (Fin.last n) g j).symm
    · rename_i i
      rw [Mirabolic.levi_last]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_succAbove_p (Fin.last n) g i).symm
    · rename_i i j
      rw [Mirabolic.levi_first]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_succAbove_succAbove (Fin.last n) g i j).symm
  rw [he, quotientReflection_apply, ← quotientReflection_insert]

end QuotientCoordinates

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "P" => mirabolic n F.Carrier
local notation "N" => Mirabolic.upperUnipotent n F.Carrier
local notation "Q" => LeftQuotient (Mirabolic.upperUnipotent n F.Carrier)
local notation "q" => reflectedMirabolicMap F n

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ n π) (hℓ : ℓ.val ≠ 0)
  (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible)
  [MeasurableSpace (LeftQuotient (Mirabolic.upperUnipotent n F.Carrier))]
  [BorelSpace (LeftQuotient (Mirabolic.upperUnipotent n F.Carrier))]
  [MeasurableSpace (KirillovQuotient n F.Carrier)] [BorelSpace (KirillovQuotient n F.Carrier)]

include hℓ hπ hirr in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
/-- A positive scalar multiple of the transported mirabolic quotient measure
gives the Kirillov pairing for the prescribed invariant positive form. -/
theorem exists_kirillovPairingNormalized_smul
    (μ : Measure Q) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ a : P, MeasurePreserving (rightTranslate N a) μ μ) (b : InvariantPositiveForm π) :
    ∃ c : NNReal, 0 < c ∧ IsKirillovPairingNormalized ψ n π ℓ b
      (c • Measure.map (reflectedKirillovQuotient (F := F.Carrier) n) μ) := by
  let Ψ := ψ.scale (-1)
  let σ : Representation ℂ G (ConjSpace V) := ConjSpace.rep π
  let L : glFunctionals Ψ n σ :=
    conjFunctional (standardCharacter_scale_neg_one_apply ψ n) ℓ
  have hL : L.val ≠ 0 :=
    (conjFunctional_val_ne_zero_iff (standardCharacter_scale_neg_one_apply ψ n) ℓ).mpr hℓ
  have hσ : IsSupercuspidal σ := isSupercuspidal_conjRep hπ
  have hirrσ : σ.IsIrreducible := by
    have h := (isIrreducible_conjComp_iff π (MonoidHom.id G) Function.surjective_id).mpr hirr
    rwa [MonoidHom.comp_id] at h
  let e₁ : Representation.Equiv (π.comp q) (mirabolicCompactInduced Ψ n) :=
    reflectedKirillovEquiv F n π ψ ℓ hℓ hπ hirr
  let e₂ : Representation.Equiv (σ.comp q) (mirabolicCompactInduced (Ψ.scale (-1)) n) :=
    reflectedKirillovEquiv F n σ Ψ L hL hσ hirrσ
  let eqQ := reflectedKirillovQuotient (F := F.Carrier) n
  let ν := Measure.map eqQ μ
  let Z (v w : V) := mirabolicQuotientProduct Ψ n (e₁ v) (e₂ (ConjSpace.equiv V w))
  let B := reflectedHermitianForm F n π b
  let C := (InvariantBilinear.equivLeft _ _ e₁.symm)
    ((InvariantBilinear.equivRight _ _ e₂.symm) (mirabolicQuotientBilinearForm Ψ n μ hμ))
  have hC (v w : V) : C.val v (ConjSpace.equiv V w) = ∫ x, Z v w x ∂μ := rfl
  have hZ (v w : V) : kirillovPairingIntegrand ψ n π ℓ v w ∘ eqQ = Z v w := by
    funext y
    obtain ⟨x, rfl⟩ := eqQ.symm.surjective y
    induction x using Quotient.inductionOn with
    | h g =>
      let a := quotientReflection n F.Carrier g
      have he : eqQ.symm (Quotient.mk _ g) = Quotient.mk _ (Mirabolic.levi a) := by
        apply eqQ.injective
        rw [eqQ.apply_symm_apply, reflectedKirillovQuotient_levi, quotientReflection_involutive]
      rw [Function.comp_apply, eqQ.apply_symm_apply, he, kirillovPairingIntegrand_mk]
      simp only [Z, mirabolicQuotientProduct_mk]
      change _ = (mirabolicCompactEval Ψ n
        (reflectedKirillovEquiv F n π ψ ℓ hℓ hπ hirr v) (Mirabolic.levi a)) *
        (mirabolicCompactEval (Ψ.scale (-1)) n
          (reflectedKirillovEquiv F n σ Ψ L hL hσ hirrσ (ConjSpace.equiv V w)) (Mirabolic.levi a))
      rw [reflectedKirillovEquiv_eval, reflectedKirillovEquiv_eval, reflectedMirabolicLevi,
        show quotientReflection n F.Carrier a = g from quotientReflection_involutive _ _ _]
      rfl
  have hI (v w : V) : Integrable (kirillovPairingIntegrand ψ n π ℓ v w) ν := by
    apply (eqQ.measurableEmbedding.integrable_map_iff).mpr
    rw [hZ]
    exact integrable_mirabolicQuotientProduct Ψ n μ _ _
  have hE (v w : V) : (∫ x, kirillovPairingIntegrand ψ n π ℓ v w x ∂ν) =
      C.val v (ConjSpace.equiv V w) := by
    change (∫ x, kirillovPairingIntegrand ψ n π ℓ v w x ∂Measure.map eqQ μ) = _
    rw [eqQ.measurableEmbedding.integral_map, hC]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (congrFun (hZ v w))
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hℓ
  change ℓ.val x ≠ 0 at hx
  have hxn : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have hbpos := b.inner_self_re_pos hxn
  obtain ⟨e⟩ := nonempty_reflectedMirabolicForms_equiv F n π hπ hirr ψ ℓ hℓ
  have hB : B ≠ 0 := by
    intro h₀
    have he := congrArg (fun f : InvariantBilinear.forms (π.comp q) (σ.comp q) (fun _ => (1 : ℂ)) =>
      f.val x (ConjSpace.equiv V x)) h₀
    change b.inner x x = 0 at he
    exact hbpos.ne' (congrArg Complex.re he)
  let z := e C / e B
  have hprop : C = z • B := e.injective (by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (fun h => hB (e.injective (h.trans (map_zero e).symm)))])
  have hvalue (v w : V) : (∫ y, kirillovPairingIntegrand ψ n π ℓ v w y ∂ν) =
      z * b.inner w v := by
    rw [hE, hprop]
    change z * (reflectedHermitianForm F n π b).val v (ConjSpace.equiv V w) = _
    rw [reflectedHermitianForm_apply]
  have hZdiag (y : Q) : ∃ t : ℂ, Z x x y = t * starRingEnd ℂ t := by
    have he := congrFun (hZ x x) y
    dsimp only [Function.comp_apply] at he
    generalize eqQ y = u at he
    induction u using Quotient.inductionOn with
    | h g =>
      exact ⟨ℓ.val (π (kirillovInclusion n g) x), he.symm⟩
  have hin : Integrable (Z x x) μ := integrable_mirabolicQuotientProduct Ψ n μ _ _
  have hpos : 0 < (∫ y, Z x x y ∂μ).re := by
    change 0 < RCLike.re (∫ y, Z x x y ∂μ)
    rw [← integral_re hin]
    apply integral_pos_of_integrable_nonneg_nonzero
      (x := eqQ.symm (Quotient.mk _ (1 : GeneralLinear n F.Carrier)))
      (Complex.continuous_re.comp (continuous_mirabolicQuotientProduct Ψ n _ _)) hin.re
    · intro y
      change 0 ≤ (Z x x y).re
      obtain ⟨t, ht⟩ := hZdiag y
      rw [ht, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg t
    · have he := congrFun (hZ x x) (eqQ.symm (Quotient.mk _ (1 : GeneralLinear n F.Carrier)))
      rw [Function.comp_apply, eqQ.apply_symm_apply, kirillovPairingIntegrand_mk, map_one,
        map_one, Module.End.one_apply, Complex.mul_conj] at he
      change (Z x x (eqQ.symm (Quotient.mk _ (1 : GeneralLinear n F.Carrier)))).re ≠ 0
      rw [← he, Complex.ofReal_re]
      exact (Complex.normSq_pos.mpr hx).ne'
  have him : (∫ y, Z x x y ∂μ).im = 0 := by
    change RCLike.im (∫ y, Z x x y ∂μ) = 0
    rw [← integral_im hin]
    apply integral_eq_zero_of_ae
    filter_upwards [] with y
    change (Z x x y).im = 0
    obtain ⟨t, ht⟩ := hZdiag y
    rw [ht, Complex.mul_conj, Complex.ofReal_im]
  have hd : (∫ y, Z x x y ∂μ) = z * b.inner x x := (hC x x).symm.trans
    ((hE x x).symm.trans (hvalue x x))
  have hzr : 0 < z.re := by
    rw [hd, ← b.inner_self_ofReal_re x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hpos
    exact pos_of_mul_pos_left hpos hbpos.le
  have hzi : z.im = 0 := by
    rw [hd, ← b.inner_self_ofReal_re x, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him).resolve_right hbpos.ne'
  have hz : (z.re : ℂ) = z := Complex.ext rfl hzi.symm
  let c : NNReal := ⟨z.re, hzr.le⟩
  refine ⟨c⁻¹, inv_pos.mpr hzr, fun v w => ⟨(hI v w).smul_measure_nnreal, ?_⟩⟩
  change (∫ y, kirillovPairingIntegrand ψ n π ℓ v w y ∂(c⁻¹ • ν)) = b.inner w v
  rw [integral_smul_nnreal_measure, hvalue, NNReal.smul_def, Complex.real_smul]
  have hc : (↑(↑c⁻¹ : ℝ) : ℂ) = z⁻¹ := by
    rw [NNReal.coe_inv, Complex.ofReal_inv]
    exact congrArg Inv.inv hz
  rw [hc, ← mul_assoc, inv_mul_cancel₀ (fun h => hzr.ne' (by rw [h]; rfl)), one_mul]

end Langlands.Shahidi
