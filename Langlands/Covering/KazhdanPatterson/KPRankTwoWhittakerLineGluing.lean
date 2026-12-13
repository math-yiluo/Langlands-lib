import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerLine

/-! # Gluing the rank-two Whittaker continuation after finite translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set
open Langlands.Analysis.Meromorphic
open scoped _root_.Topology

set_option maxHeartbeats 800000 in
/-- Combine the line factorizations for a finite sum of translated sections. Here `S` is the
finite Whittaker expression before its Euler factor `L`. The bridge identity relates
`A * P * S` to the translated Eisenstein Whittaker coefficients, with `P` the product of
coordinate Jacquet integrals. The product `Q * P` normalizes the continued expressions `F i`.
If `L = R * G` on the half-plane, the continuation there agrees with
`(G * Q / A) * ∑ i ∈ I, c i * F i` on the common dense domain away from the zeros of `P`.
The resulting residue is obtained from the normalized limits of the `F i`. -/
theorem exists_kpRankTwoWhittakerContinuation_of_line
    {ι : Type*} (I : Finset ι) {b₀ b : ℝ} (hb : b₀ < b) (hbpos : 0 < b)
    {A P Q R G L S B : ℂ → ℂ} {F W c : ι → ℂ → ℂ}
    {V : ι → Set (Fin 2 → ℂ)} {C : ℂ} {ρ : ι → ℂ}
    (hA : Meromorphic A) (hQ : Meromorphic Q) (hG : Meromorphic G)
    (hA₀ : ∀ z, b₀ < z.re → A z ≠ 0)
    (hP : AnalyticOnNhd ℂ P {z | b₀ < z.re})
    (hP₀ : ∃ z, b₀ < z.re ∧ P z ≠ 0)
    (hL : ∀ z, b₀ < z.re → L z = R z * G z)
    (hLS : ContinuousOn (fun z => L z * S z) {z | b₀ < z.re ∧ P z ≠ 0})
    (hF : ∀ i ∈ I, Meromorphic (F i))
    (hc : ∀ i ∈ I, Meromorphic (c i)) (hc₀ : ∀ i ∈ I, ContinuousAt (c i) 0)
    (hV : ∀ i ∈ I, IsOpen (V i) ∧ Dense (V i))
    (hFact : ∀ i ∈ I, ∀ ν ∈ V i,
      let z := kpRankTwoRootDifference ν
      b₀ < z.re → F i z * (Q z * P z) = R z * W i z)
    (hBridge : ∀ z, b₀ < z.re → A z * P z * S z = ∑ i ∈ I, c i z * W i z)
    (hB₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B z ≠ 0)
    (hFlim : ∀ i ∈ I, Tendsto (fun z => B z * F i z) (𝓝[≠] 0) (𝓝 (ρ i)))
    (hReg : Tendsto (fun z => (z / 2) * (G z * Q z / A z) / B z) (𝓝[≠] 0) (𝓝 C)) :
    ∃ Φ : ℂ → ℂ, Meromorphic Φ ∧
      (∀ z, b < z.re → Φ z = L z * S z) ∧
      Tendsto (fun z => (z / 2) * Φ z) (𝓝[≠] 0) (𝓝 (C * ∑ i ∈ I, c i 0 * ρ i)) := by
  let ℓ := kpRankTwoRootDifference
  let H := {z : ℂ | b₀ < z.re}
  let D := ⋂ i : I, V i.val
  let E := ℓ '' (ℓ ⁻¹' H ∩ D)
  let M := fun z => (G z * Q z / A z) * ∑ i ∈ I, c i z * F i z
  have hD : Dense D := dense_iInter_of_isOpen (fun i : I => (hV i i.property).1)
    (fun i : I => (hV i i.property).2)
  have hℓ : Function.Surjective ℓ :=
    fun z => ⟨z • kpRankTwoRootDirection, kpRankTwoRootDifference_smul_direction z⟩
  have hE : H ⊆ closure E :=
    subset_closure_image_inter_preimage_of_dense hD (isOpen_halfPlane b₀)
      ℓ.toContinuousLinearMap.continuous hℓ
  have hM : Meromorphic M :=
    ((hG.fun_mul hQ).fun_div hA).fun_mul
      (Meromorphic.fun_sum fun i hi => (hc i hi).fun_mul (hF i hi))
  have heq : ∀ z ∈ E, b₀ < z.re → P z ≠ 0 → L z * S z = M z := by
    intro z hzE hz hzP
    obtain ⟨ν, hν, rfl⟩ := hzE
    let z := ℓ ν
    change b₀ < z.re at hz
    change P z ≠ 0 at hzP
    have hsum : (∑ i ∈ I, c i z * F i z) * (Q z * P z) =
        R z * ∑ i ∈ I, c i z * W i z := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := hFact i hi ν (mem_iInter.mp hν.2 ⟨i, hi⟩) hz
      rw [mul_assoc, h, mul_left_comm (c i z)]
    apply mul_right_cancel₀ (mul_ne_zero (hA₀ z hz) hzP)
    change (L z * S z) * (A z * P z) = M z * (A z * P z)
    calc
      _ = G z * (R z * (A z * P z * S z)) := by rw [hL z hz]; ring
      _ = G z * ((∑ i ∈ I, c i z * F i z) * (Q z * P z)) := by rw [hBridge z hz, hsum]
      _ = _ := by
        dsimp [M]
        field_simp [hA₀ z hz]
  obtain ⟨Φ, hΦ, hright, hleft⟩ := exists_meromorphic_eq_halfPlane_of_lt hb
    (S := fun z => L z * S z) (L := fun _ => 1) hP hP₀ hLS hM (Meromorphic.const 1) hE heq
  refine ⟨Φ, hΦ, fun z hz => by simpa only [one_mul] using hright z hz, ?_⟩
  have hsumlim := tendsto_finsetSum I fun i hi =>
    ((hc₀ i hi).tendsto.mono_left nhdsWithin_le_nhds).mul (hFlim i hi)
  have hbelow : ∀ᶠ z : ℂ in 𝓝[≠] 0, z.re < b :=
    nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simpa only [mem_ofPred_eq, Complex.zero_re] using hbpos))
  apply (hReg.mul hsumlim).congr'
  filter_upwards [hB₀, hbelow] with z hzB hz
  rw [hleft z hz, one_mul]
  change ((z / 2) * (G z * Q z / A z) / B z) * (∑ i ∈ I, c i z * (B z * F i z)) =
    (z / 2) * ((G z * Q z / A z) * ∑ i ∈ I, c i z * F i z)
  simp_rw [mul_left_comm (c _ z) (B z), ← Finset.mul_sum]
  rw [← mul_assoc, div_mul_cancel₀ _ hzB, mul_assoc]

end Langlands.KazhdanPatterson
