import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishing.CocentreNormSubgroup
import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.InitialSimilitude
import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.SplitNorm
import Langlands.BaseChange.Unitary.SimilitudeLeviProductLevel

/-! # Integral cocentre points are norms -/

noncomputable section

set_option autoImplicit false

open Additive Langlands.ClassFieldTheory.Local Langlands.LocalClassField
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

attribute [local instance] baseCoefficientAlgebra

private theorem scalarNorm_preimage_of_discreteValuation_one (c : Fˣ)
    (hc : (LocalFieldData.ofInstances F).discreteValuation (c : F) = 1) :
    ∃ c' : D.extension.Lˣ, D.scalarNorm c' = c := by
  have ho : normalizedUnitOrder F (ofMul c) = 0 := by
    change -WithZero.log ((LocalFieldData.ofInstances F).discreteValuation (c : F)) = 0
    simp [hc]
  exact D.extension.mem_norm_range_of_order_zero c ho

private def coefficientTensor :
    (D.base.M ⊗[F] D.extension.L) ≃+* D.upper.M :=
  (Algebra.TensorProduct.comm F D.base.M D.extension.L).toRingEquiv.trans D.tensorCoordinates

private theorem coefficientTensor_tmul (m : D.base.M) (x : D.extension.L) :
    D.coefficientTensor (m ⊗ₜ[F] x) = D.upper.scalar x * D.coefficientExtend m :=
  D.tensorCoordinates_tmul x m

private theorem coefficientTensor_conj (x : D.base.M ⊗[F] D.extension.L) :
    D.coefficientTensor (Algebra.TensorProduct.congr D.baseConj
      (AlgEquiv.refl : D.extension.L ≃ₐ[F] D.extension.L) x) =
        D.upper.unitary.coefficientConjugation (D.coefficientTensor x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m s =>
    have hs : D.upper.unitary.coefficientConjugation (D.upper.scalar s) = D.upper.scalar s :=
      (D.upper.fixedCoefficients _).mpr ⟨s, rfl⟩
    change D.coefficientTensor (D.baseConj m ⊗ₜ[F] s) = _
    rw [D.coefficientTensor_tmul, D.coefficientTensor_tmul, map_mul, hs,
      ← D.coefficientExtend_conj, D.baseConj_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem coefficientTensor_action (x : D.base.M ⊗[F] D.extension.L) :
    D.coefficientTensor (tensorFactorAut D.base.M D.generator x) =
      D.coefficientAction (D.coefficientTensor x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m s =>
    rw [tensorFactorAut_tmul, D.coefficientTensor_tmul, D.coefficientTensor_tmul, map_mul,
      D.coefficientAction_scalar, D.coefficientAction_extend]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem isCocentreNorm_of_integral_multiplier_field (hM : IsField D.base.M)
    (p : D.base.cocentre) (hc : (LocalFieldData.ofInstances F).discreteValuation (p.val.2 : F) = 1) :
    D.IsCocentreNorm p := by
  classical
  let E := D.base.M
  let L := D.extension.L
  let : Field E := hM.toField
  let : Module.Finite F E := D.baseConj_cyclic.1
  let : IsAbelianGalois F E := D.baseConj_cyclic.isAbelianGalois
  let ν := p.val.2
  let τ := D.baseConj
  let Tx := Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[F] L)
  let v := normalizedUnitOrder F
  have hν : v (ofMul ν) = 0 := by
    change -WithZero.log ((LocalFieldData.ofInstances F).discreteValuation (p.val.2 : F)) = 0
    simp [hc]
  obtain ⟨c, hNc⟩ := D.scalarNorm_preimage_of_discreteValuation_one ν hc
  have hνEven : Even (v (ofMul ν)) := hν.symm ▸ ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := (D.mem_base_norm_range_iff_even hM ν).mpr hνEven
  have ha' : (a : E) * τ a = algebraMap F E (ν : F) := by
    rw [← D.algebraMap_norm_base]
    exact congrArg (algebraMap F E) (congrArg Units.val ha)
  obtain ⟨c', x₁, hx₁, hc'⟩ : ∃ (c' : Lˣ) (x₁ : (E ⊗[F] L)ˣ),
      (x₁ : E ⊗[F] L) * Tx x₁ = 1 ⊗ₜ[F] (c' : L) ∧ Algebra.norm F (c' : L) = ν := by
    by_cases hEven : ∀ i : D.extension.I, Even (Module.finrank F (D.extension.B i))
    · obtain ⟨x₁, hx₁⟩ := D.exists_mul_conj_eq_tmul_of_even_components hM τ (AlgHom.id F E)
        (fun _ => rfl) c hEven
      exact ⟨c, x₁, hx₁, congrArg Units.val hNc⟩
    · push Not at hEven
      obtain ⟨i, hi⟩ := hEven
      exact D.extension.exists_mul_conj_eq_tmul_of_odd_component τ a ν ha' c hNc i
        (Nat.not_even_iff_odd.mp hi)
  have hx₁pow : ((x₁ ^ n : (E ⊗[F] L)ˣ) : E ⊗[F] L) * Tx (x₁ ^ n : (E ⊗[F] L)ˣ) =
      1 ⊗ₜ[F] ((c' ^ n : Lˣ) : L) := by
    simp only [Units.val_pow_eq_pow_val, map_pow, ← mul_pow, hx₁]
    exact (map_pow (Algebra.TensorProduct.includeRight : L →ₐ[F] E ⊗[F] L) _ n).symm
  have hc'pow : Algebra.norm F ((c' ^ n : Lˣ) : L) = ((ν ^ n : Fˣ) : F) := by
    simp only [Units.val_pow_eq_pow_val, map_pow, hc']
  have hτ (x : E) : τ (τ x) = x := funext (D.base.unitary.c_involutive x)
  have hmax (I : Ideal E) (hI : I.IsMaximal) (x : E) (hx : x ∈ I) : τ x ∈ I := by
    have h := I.eq_bot_or_top.resolve_right hI.ne_top
    rw [h, Ideal.mem_bot] at hx ⊢
    rw [hx, map_zero]
  obtain ⟨e, he⟩ : ∃ e : E, τ e ≠ e := by
    by_contra hn
    push Not at hn
    have h := D.baseConj_cyclic.2.2.2.1
    rw [show D.baseConj = 1 from AlgEquiv.ext hn, orderOf_one] at h
    omega
  have hu : IsUnit (τ e - e) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)
  have hd : (p.val.1 : E) * τ p.val.1 = algebraMap F E ((ν ^ n : Fˣ) : F) := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact (D.base.mem_cocentre_iff _ _).mp p.property
  obtain ⟨x, hx, hN⟩ := exists_mul_eq_tmul_of_etale τ hτ hmax (AlgHom.id F E) e hu
    v (D.mem_base_norm_range_iff_even hM) D.cyclic
    D.extension.mem_norm_range_of_order_zero p.val.1 (ν ^ n) hd (x₁ ^ n) (c' ^ n) hx₁pow hc'pow
  let f := Units.map D.coefficientTensor.toMonoidHom
  let y := f x
  have hy : (y : D.upper.M) * D.upper.unitary.coefficientConjugation y = D.upper.scalar c' ^ n := by
    change D.coefficientTensor (x : E ⊗[F] L) *
      D.upper.unitary.coefficientConjugation (D.coefficientTensor x) = _
    rw [← D.coefficientTensor_conj, ← map_mul, hx, D.coefficientTensor_tmul, map_one, mul_one,
      Units.val_pow_eq_pow_val, map_pow]
  refine ⟨⟨(y, c'), (D.upper.mem_cocentre_iff _ _).mpr hy⟩, ?_, Units.ext hc'.symm⟩
  have hf (z : (E ⊗[F] L)ˣ) : f (Units.mapEquiv
      (tensorFactorAut E D.generator).toRingEquiv.toMulEquiv z) =
        Units.mapEquiv D.coefficientAction.toMulEquiv (f z) :=
    Units.ext (D.coefficientTensor_action z)
  change Units.map D.coefficientExtend.toMonoidHom p.val.1 =
    orderedNorm (Units.mapEquiv D.coefficientAction.toMulEquiv) D.degree (f x)
  rw [← orderedNorm_hom f _ _ hf]
  apply Units.ext
  change D.coefficientExtend p.val.1 =
    D.coefficientTensor ((orderedNorm _ _ x : (E ⊗[F] L)ˣ) : E ⊗[F] L)
  rw [val_orderedNorm_unitsMap, hN, Algebra.TensorProduct.algebraMap_apply,
    D.coefficientTensor_tmul, map_one, one_mul]
  rfl

private theorem discreteValuation_of_split_first (P : D.base.SplitCoefficients) (d : D.base.Mˣ)
    (hd : ∀ w, (D.base.unitary.localData w).discreteValuation ((d : D.base.M) w) = 1) :
    (LocalFieldData.ofInstances F).discreteValuation (P.ringEquiv (d : D.base.M)).1 = 1 := by
  let T := LocalFieldData.ofInstances F
  let f := (RingHom.fst F F).comp P.ringEquiv.toRingHom
  have hf : Continuous f := continuous_fst.comp P.homeomorph.continuous
  have hcompact (x : D.base.M)
      (hx : ∀ w, (D.base.unitary.localData w).discreteValuation (x w) = 1) :
      HasCompactPowers x :=
    (HasCompactPowers.pi_iff _).mpr fun w =>
      (HasCompactPowers.iff_mem_integers _ _).mpr
        (((D.base.unitary.localData w).mem_integers_iff_discreteValuation_le_one _).mpr (hx w).le)
  have h₁ := (T.mem_integers_iff_discreteValuation_le_one _).mp
    ((HasCompactPowers.iff_mem_integers T _).mp ((hcompact d hd).map f.toMonoidHom hf))
  have hd' (w : D.base.unitary.W) :
      (D.base.unitary.localData w).discreteValuation ((d⁻¹ : D.base.Mˣ).val w) = 1 := by
    let m := Units.map (Pi.evalRingHom D.base.unitary.B w).toMonoidHom d
    change (D.base.unitary.localData w).discreteValuation (m⁻¹ : (D.base.unitary.B w)ˣ).val = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, show
      (D.base.unitary.localData w).discreteValuation m.val = 1 from hd w, inv_one]
  have h₂ := (T.mem_integers_iff_discreteValuation_le_one _).mp
    ((HasCompactPowers.iff_mem_integers T _).mp
      ((hcompact (d⁻¹ : D.base.Mˣ).val hd').map f.toMonoidHom hf))
  let d₁ := Units.map f.toMonoidHom d
  change T.discreteValuation (d₁ : F) = 1
  change T.discreteValuation (d₁ : F) ≤ 1 at h₁
  change T.discreteValuation (d₁⁻¹ : Fˣ).val ≤ 1 at h₂
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂
  exact h₁.antisymm ((inv_le_one₀ (pos_iff_ne_zero.mpr
    ((map_ne_zero _).mpr d₁.ne_zero))).mp h₂)

private theorem isCocentreNorm_of_integral_split (P : D.base.SplitCoefficients)
    {p : D.base.cocentre} (hp : D.IsIntegralCocentrePoint p) : D.IsCocentreNorm p := by
  let P' := D.upperSplitCoefficients P
  let L := D.extension.L
  let e := (Units.mapEquiv P.ringEquiv.toMulEquiv).trans MulEquiv.prodUnits
  let e' := (Units.mapEquiv P'.ringEquiv.toMulEquiv).trans MulEquiv.prodUnits
  let d := e p.val.1
  have hd : d.1 * d.2 = p.val.2 ^ n := by
    apply Units.ext
    have h := congrArg (fun m => (P.ringEquiv m).1) ((D.base.mem_cocentre_iff _ _).mp p.property)
    change d.1.val * d.2.val = (p.val.2 ^ n).val
    simp only [map_mul, map_pow, P.conjugation_apply, P.scalar_apply,
      Units.val_pow_eq_pow_val] at h ⊢
    exact h
  obtain ⟨u, hu⟩ := D.scalarNorm_preimage_of_discreteValuation_one d.1
    (D.discreteValuation_of_split_first P _ hp.1)
  obtain ⟨c, hc⟩ := D.scalarNorm_preimage_of_discreteValuation_one p.val.2 hp.2
  let q := e'.symm (u, c ^ n / u)
  have hq : e' q = (u, c ^ n / u) := e'.apply_symm_apply _
  have hq' : P'.ringEquiv (q : D.upper.M) = (u.val, (c ^ n / u).val) :=
    congrArg (fun p : Lˣ × Lˣ => (p.1.val, p.2.val)) hq
  have hqc : (q : D.upper.M) * D.upper.unitary.coefficientConjugation q = D.upper.scalar c ^ n := by
    apply P'.ringEquiv.injective
    rw [map_mul, P'.conjugation_apply, hq', map_pow, P'.scalar_apply]
    have hx : u * (c ^ n / u) = c ^ n := by rw [mul_comm, div_mul_cancel]
    have h := congrArg Units.val hx
    exact Prod.ext h (by rw [mul_comm]; exact h)
  refine ⟨⟨(q, c), (D.upper.mem_cocentre_iff _ _).mpr hqc⟩, ?_, hc.symm⟩
  apply e'.injective
  let a := Units.map (algebraMap F L).toMonoidHom
  let σ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
  let σM := Units.mapEquiv D.coefficientAction.toMulEquiv
  let σPair := MulEquiv.prodCongr σ σ
  have hExtend : e' (Units.map D.coefficientExtend.toMonoidHom p.val.1) = (a d.1, a d.2) := by
    apply Prod.ext <;> apply Units.ext
    · exact congrArg Prod.fst (D.upperSplitCoefficients_extend P p.val.1)
    · exact congrArg Prod.snd (D.upperSplitCoefficients_extend P p.val.1)
  have hAction (z : D.upper.Mˣ) : e' (σM z) = σPair (e' z) := by
    apply Prod.ext <;> apply Units.ext
    · exact congrArg Prod.fst (D.upperSplitCoefficients_action P z)
    · exact congrArg Prod.snd (D.upperSplitCoefficients_action P z)
  have hNorm₂ : D.scalarNorm (c ^ n / u) = d.2 := by
    rw [map_div, map_pow, hc, hu, ← hd, mul_comm, mul_div_cancel_right]
  change _ = e'.toMonoidHom (orderedNorm σM D.degree q)
  have hq'' : e'.toMonoidHom q = (u, c ^ n / u) := hq
  rw [hExtend, orderedNorm_hom e'.toMonoidHom σM σPair hAction, hq'']
  apply Prod.ext
  · change a d.1 = (MonoidHom.fst Lˣ Lˣ) (orderedNorm σPair D.degree _)
    rw [orderedNorm_hom (MonoidHom.fst _ _) σPair σ (fun _ => rfl)]
    rw [orderedNorm_generatorUnits]
    exact congrArg a hu.symm
  · change a d.2 = (MonoidHom.snd Lˣ Lˣ) (orderedNorm σPair D.degree _)
    rw [orderedNorm_hom (MonoidHom.snd _ _) σPair σ (fun _ => rfl)]
    rw [orderedNorm_generatorUnits]
    exact congrArg a hNorm₂.symm

/-- Every integral point of the determinant-multiplier cocentre has a cyclic norm preimage. -/
theorem isCocentreNorm_of_integral {p : D.base.cocentre} (hp : D.IsIntegralCocentrePoint p) :
    D.IsCocentreNorm p := by
  by_cases hM : IsField D.base.M
  · exact D.isCocentreNorm_of_integral_multiplier_field hM p hp.2
  · obtain ⟨P⟩ := D.base.nonempty_splitCoefficients_iff.mpr hM
    exact D.isCocentreNorm_of_integral_split P hp

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
