import Langlands.Covering.GenuineBorelIntertwiningTorus
import Langlands.Covering.GenuineEisensteinContinuation
import Langlands.Global.AdelicGLBorelWeights

/-! # The induced law of the Borel intertwining integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Global.AdelicBlockDeterminantCharacter Langlands.Global.PrimitiveAdelicHeight
open scoped NNReal

universe u v

variable {r : ℕ}

section Ring

variable {R : Type u} [CommRing R]

/-- Conjugating the diagonal matrix `diag(t)` by the permutation matrix `P_w` (with
`P_w e_b = e_{w b}`) permutes its entries: `P_w⁻¹ diag(t) P_w = diag(t ∘ w)`. -/
theorem permGL_inv_mul_diagonalMatrixUnits_mul (w : Equiv.Perm (Fin r)) (t : Fin r → Rˣ) :
    (GroupScheme.GeneralLinear.permGL R w)⁻¹ *
        GroupScheme.GeneralLinear.diagonalMatrixUnits R t * GroupScheme.GeneralLinear.permGL R w =
      GroupScheme.GeneralLinear.diagonalMatrixUnits R (t ∘ w) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  ext a b
  simp only [Units.val_mul, GroupScheme.GeneralLinear.coe_permGL,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_mul, Matrix.mul_diagonal,
    GroupScheme.GeneralLinear.permMatrix, Matrix.of_apply, Function.comp_apply]
  split_ifs with h
  · subst h
    simp
  · simp

end Ring

section Weights

private theorem sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (q : α → Prop) [DecidablePred q]
    (f : α → ℝ) : ∑ a : Subtype q, f a = ∑ a, if q a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun a => by simp) f).symm

/-- **The positive roots and a permutation.** For a permutation `w` and `x : Fin r → ℝ`, the sum
of `x_{w i} - x_{w j}` over `i < j`, plus twice the sum of `x_i - x_j` over the coordinates
`(i, j)` of `N_w` (positions `i < j` with `w⁻¹ j < w⁻¹ i`), is the sum of `x_i - x_j` over
`i < j`. -/
theorem sum_positiveRoots_comp_perm_add (w : Equiv.Perm (Fin r)) (x : Fin r → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (x (w i) - x (w j))) +
        2 * ∑ ij : UnitriangularPatternEntry (weylMinusPattern w⁻¹),
          (x ij.val.val.1 - x ij.val.val.2) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) := by
  have hA (G : Fin r → Fin r → ℝ) : ∑ i, ∑ j ∈ Finset.Ioi i, G i j =
      ∑ p : Fin r × Fin r, if p.1 < p.2 then G p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  let e : UnitriangularPatternEntry (weylMinusPattern w⁻¹) ≃
      {p : Fin r × Fin r // p.1 < p.2 ∧ w⁻¹ p.2 < w⁻¹ p.1} :=
    { toFun := fun ij => ⟨ij.val.val, ij.val.property, ij.property.2⟩
      invFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.1, p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hB : ∑ ij : UnitriangularPatternEntry (weylMinusPattern w⁻¹),
      (x ij.val.val.1 - x ij.val.val.2) =
      ∑ p : Fin r × Fin r, if p.1 < p.2 ∧ w⁻¹ p.2 < w⁻¹ p.1 then x p.1 - x p.2 else 0 := by
    rw [← sum_subtype_eq_sum_ite (fun p : Fin r × Fin r => p.1 < p.2 ∧ w⁻¹ p.2 < w⁻¹ p.1)
      (fun p => x p.1 - x p.2)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hC : ∑ p : Fin r × Fin r, (if p.1 < p.2 then x (w p.1) - x (w p.2) else 0) =
      ∑ p : Fin r × Fin r, if w⁻¹ p.1 < w⁻¹ p.2 then x p.1 - x p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodCongr w w) _ _ fun p => by simp
  have hD : ∑ p : Fin r × Fin r,
      (if p.2 < p.1 ∧ w⁻¹ p.1 < w⁻¹ p.2 then x p.1 - x p.2 else 0) =
      -∑ p : Fin r × Fin r, if p.1 < p.2 ∧ w⁻¹ p.2 < w⁻¹ p.1 then x p.1 - x p.2 else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    generalize (w⁻¹ : Equiv.Perm (Fin r)) = u
    by_cases hc : p.2 < p.1 ∧ u p.1 < u p.2 <;> simp [hc]
  have hE (p : Fin r × Fin r) :
      (if w⁻¹ p.1 < w⁻¹ p.2 then x p.1 - x p.2 else 0) +
        2 * (if p.1 < p.2 ∧ w⁻¹ p.2 < w⁻¹ p.1 then x p.1 - x p.2 else 0) =
      (if p.1 < p.2 then x p.1 - x p.2 else 0) +
        ((if p.2 < p.1 ∧ w⁻¹ p.1 < w⁻¹ p.2 then x p.1 - x p.2 else 0) +
          (if p.1 < p.2 ∧ w⁻¹ p.2 < w⁻¹ p.1 then x p.1 - x p.2 else 0)) := by
    have hinj : Function.Injective (w⁻¹ : Equiv.Perm (Fin r)) := (w⁻¹).injective
    generalize (w⁻¹ : Equiv.Perm (Fin r)) = u at hinj ⊢
    rcases lt_trichotomy (u p.1) (u p.2) with h' | h' | h'
    · rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, h', h.not_gt, h'.not_gt]
      · exact absurd h' (by rw [h]; exact lt_irrefl _)
      · simp [h, h', h.not_gt, h'.not_gt]
    · have h : p.1 = p.2 := hinj h'
      simp [h]
    · rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, h', h.not_gt, h'.not_gt]
        ring
      · exact absurd h' (by rw [h]; exact lt_irrefl _)
      · simp [h, h', h.not_gt, h'.not_gt]
  rw [hA (fun i j => x (w i) - x (w j)), hA (fun i j => x i - x j), hB]
  rw [hC, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun p _ => hE p]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hD]
  ring

/-- **Weyl conjugation of the half modulus.** For positive reals `a_i` and a permutation `w`,
`∏_i a_{w i}^{ρ_i} · ∏_{(i,j)} a_i / a_j = ∏_i a_i^{ρ_i}`, where `ρ = borelRho r` and the
second product runs over the coordinates `(i, j)` of `N_w`. -/
theorem prod_rpow_borelRho_comp_perm_mul (w : Equiv.Perm (Fin r)) (a : Fin r → ℝ)
    (ha : ∀ i, 0 < a i) :
    (∏ i, a (w i) ^ borelRho r i) *
        ∏ ij : UnitriangularPatternEntry (weylMinusPattern w⁻¹), a ij.val.val.1 / a ij.val.val.2 =
      ∏ i, a i ^ borelRho r i := by
  have hpos1 : 0 < ∏ i, a (w i) ^ borelRho r i :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha _) _
  have hpos2 : 0 < ∏ ij : UnitriangularPatternEntry (weylMinusPattern w⁻¹),
      a ij.val.val.1 / a ij.val.val.2 :=
    Finset.prod_pos fun ij _ => div_pos (ha _) (ha _)
  have hpos3 : 0 < ∏ i, a i ^ borelRho r i :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha _) _
  apply Real.log_injOn_pos (mul_pos hpos1 hpos2) hpos3
  rw [Real.log_mul hpos1.ne' hpos2.ne',
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha _) _).ne'),
    Real.log_prod (fun ij _ => (div_pos (ha _) (ha _)).ne'),
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha _) _).ne')]
  simp_rw [Real.log_rpow (ha _), Real.log_div (ha _).ne' (ha _).ne']
  have h := sum_positiveRoots_comp_perm_add w (fun i => Real.log (a i))
  have h1 := sum_positiveRoots (r := r) (fun i => Real.log (a (w i)))
  have h2 := sum_positiveRoots (r := r) (fun i => Real.log (a i))
  beta_reduce at h h1 h2
  have h1' : ∑ i, 2 * borelRho r i * Real.log (a (w i)) =
      2 * ∑ i, borelRho r i * Real.log (a (w i)) := by
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  have h2' : ∑ i, 2 * borelRho r i * Real.log (a i) = 2 * ∑ i, borelRho r i * Real.log (a i) := by
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  linarith

end Weights

section Adeles

variable {K : Type u} [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

/-- The value of the half modulus `δ_B^{1/2}` at the diagonal matrix with idele entries `t` is the
positive real number `∏_i |t_i|^{ρ_i}`. -/
theorem parabolicHalfCharacter_borelDiagonal (t : Fin r → Ideles K) :
    ((parabolicHalfCharacter K (BlockShape.singletons r)
      ⟨(borelDiagonal K r t : AdelicGL K r),
        (BlockShape.singletons_mem_parabolic_iff _ _).mpr (borelDiagonal K r t).2⟩ : ℂˣ) : ℂ) =
      ((∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ borelRho r i : ℝ) : ℂ) := by
  rw [← norm_parabolicHalfCharacter_borelDiagonal]
  have hm : (BlockShape.singletons r).leviInParabolic (Adeles K)
      (BlockShape.singletonLevi (Adeles K) t) =
      ⟨(borelDiagonal K r t : AdelicGL K r),
        (BlockShape.singletons_mem_parabolic_iff _ _).mpr (borelDiagonal K r t).2⟩ := by
    apply Subtype.ext
    apply Units.ext
    exact BlockShape.leviEmbedding_singletonLevi_val (Adeles K) t
  rw [← hm, parabolicHalfCharacter_section, coe_leviHalfCharacter, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

variable {E : Type v} [Group E]

/-- The preimage `T̃(𝔸_K)` of the adelic diagonal torus in the cover: the elements lying over
diagonal matrices with idele entries. -/
def borelTorusPreimage (p : E →* AdelicGL K r) : Subgroup E :=
  (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)).range.comap p

variable {p : E →* AdelicGL K r}

theorem mem_borelTorusPreimage_iff {e : E} :
    e ∈ borelTorusPreimage p ↔
      ∃ t : Fin r → Ideles K, p e = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t :=
  ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

/-- The preimage of the diagonal torus lies in the preimage of the Borel subgroup. -/
theorem borelTorusPreimage_le_borelPreimage : borelTorusPreimage p ≤ borelPreimage p := by
  intro e he
  obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp he
  change p e ∈ (BlockShape.singletons r).parabolic (AdeleRing (𝓞 K) K)
  rw [ht]
  exact (BlockShape.singletons_mem_parabolic_iff _ _).mpr (borelDiagonal K r t).2

/-- The half modulus of an element of the cover lying over a diagonal matrix `diag(t)` is
`∏_i |t_i|^{ρ_i}`. -/
theorem borelHalfModulus_of_map_eq_diagonal {e : E} (he : e ∈ borelPreimage p)
    {t : Fin r → Ideles K} (hpe : p e = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) :
    (borelHalfModulus p ⟨e, he⟩ : ℂ) =
      ((∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ borelRho r i : ℝ) : ℂ) := by
  have h : (⟨p e, he⟩ : (BlockShape.singletons r).parabolic (Adeles K)) =
      ⟨(borelDiagonal K r t : AdelicGL K r),
        (BlockShape.singletons_mem_parabolic_iff _ _).mpr (borelDiagonal K r t).2⟩ :=
    Subtype.ext hpe
  rw [← parabolicHalfCharacter_borelDiagonal, ← h]
  rfl

variable [TopologicalSpace E] {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- **The torus law of the Borel intertwining integral.** Let the projection `p` have central
kernel killed by a positive integer `n`, let `l` be a homomorphic lift of the adelic upper
unitriangular group compatible with the block lifts of `U`, and let `μ` be an additive Haar measure
on `𝔸_K`. Let `M` be a subgroup of the preimage of the diagonal torus (so its elements lie over
diagonal matrices, and `M` lies in the preimage of the Borel subgroup), and let `χ'` be the conjugate of the character `χ` of `M` by `s(P_w)`. If
`f(m e) = χ(m) δ_B^{1/2}(m) f(e)` for `m ∈ M`, then
`I_w f (m g) = χ'(m) δ_B^{1/2}(m) I_w f (g)` for `m ∈ M`. No integrability is assumed. -/
theorem borelIntertwiningIntegral_torus_mul {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (M : Subgroup E) (hM : M ≤ borelPreimage p)
    (hT : M ≤ borelTorusPreimage p)
    (w : Equiv.Perm (Fin r)) (χ χ' : M →* ℂˣ)
    (hχ : IsConjugateCharacter (s (GroupScheme.GeneralLinear.permGL K w)) χ χ')
    (f : E → ℂ)
    (hf : ∀ (m : M) (e : E), f (m * e) = (χ m : ℂ) * (borelHalfModulus p ⟨m, hM m.2⟩ : ℂ) * f e)
    (m : M) (g : E) :
    borelIntertwiningIntegral U μ w f (m * g) =
      (χ' m : ℂ) * (borelHalfModulus p ⟨m, hM m.2⟩ : ℂ) * borelIntertwiningIntegral U μ w f g := by
  obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp (hT m.2)
  obtain ⟨hx, -⟩ := id hχ
  have hm₀ : (s (GroupScheme.GeneralLinear.permGL K w))⁻¹ * (m : E) *
      s (GroupScheme.GeneralLinear.permGL K w) ∈ M :=
    (Subgroup.mem_set_normalizer_iff''.mp hx m).mp m.2
  let m₀ : M := ⟨_, hm₀⟩
  have hχm : χ' m = χ m₀ := hχ.apply_eq rfl
  have hpσ : p (s (GroupScheme.GeneralLinear.permGL K w)) =
      GroupScheme.GeneralLinear.permGL (Adeles K) w := by
    rw [U.map_rational, permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation,
      permGL_eq_permutation]
  have hpm₀ : p (m₀ : E) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (t ∘ w) := by
    change p ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ * (m : E) *
      s (GroupScheme.GeneralLinear.permGL K w)) = _
    rw [map_mul, map_mul, map_inv, hpσ, ht, permGL_inv_mul_diagonalMatrixUnits_mul]
  rw [borelIntertwiningIntegral_diagonal_mul U hn hcent hpow l hl μ w f t m ht _
    (fun e => hf m₀ e) g, hχm, borelHalfModulus_of_map_eq_diagonal (hM m₀.2) hpm₀,
    borelHalfModulus_of_map_eq_diagonal (hM m.2) ht,
    ← prod_rpow_borelRho_comp_perm_mul w (fun i => ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ))
      (fun i => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero))]
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **The intertwining integral keeps the induced law.** Under the hypotheses of
`borelIntertwiningIntegral_torus_mul`, if `f` satisfies the induced law `IsBorelInducedLaw` for
`M` and `χ`, then `I_w f` satisfies it for `M` and the conjugate character `χ'`. -/
theorem isBorelInducedLaw_borelIntertwiningIntegral {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (M : Subgroup E) (hM : M ≤ borelPreimage p)
    (hT : M ≤ borelTorusPreimage p)
    (w : Equiv.Perm (Fin r)) (χ χ' : M →* ℂˣ)
    (hχ : IsConjugateCharacter (s (GroupScheme.GeneralLinear.permGL K w)) χ χ')
    (f : E → ℂ) (hf : IsBorelInducedLaw p U M hM χ f) :
    IsBorelInducedLaw p U M hM χ' (borelIntertwiningIntegral U μ w f) :=
  ⟨fun m g => borelIntertwiningIntegral_torus_mul U hn hcent hpow l hl μ M hM hT w χ χ' hχ f
      hf.1 m g,
    fun h x g => borelIntertwiningIntegral_unipotentLift_mul U hn hcent hpow l hl μ w f hf.2 h x g⟩

end Adeles

end Langlands.Covering.GenuineAutomorphic
