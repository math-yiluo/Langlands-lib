import Langlands.BaseChange.RegularCentralizer
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleClopenNeighborhood

/-! # Regular non-norms near a semisimple non-norm -/

noncomputable section

open Filter Matrix Module Set Topology
open scoped Matrix.Norms.Operator

namespace Langlands.BaseChange

open JacquetLanglands HarmonicAnalysis.UnitConjugation

universe u v

private theorem eventually_exists_unit_pow_eq {F R : Type*} [NontriviallyNormedField F]
    [CharZero F] [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] {l : ℕ} (hl : 0 < l) :
    ∀ᶠ y : R in 𝓝 1, ∃ r : Rˣ, (r : R) ^ l = y := by
  have hp := KazhdanPatterson.powerMapOpenAtOne_units (F := F) (R := R)
    l (Nat.cast_ne_zero.mpr hl.ne')
  have hrange : ∀ᶠ y : Rˣ in 𝓝 1, ∃ r : Rˣ, r ^ l = y := by
    change (Set.range (fun r : Rˣ => r ^ l)) ∈ 𝓝 1
    rw [← hp]
    exact Filter.range_mem_map
  rw [← show Filter.map (Units.val : Rˣ → R) (𝓝 1) = 𝓝 (1 : R) from
    Units.isOpenEmbedding_val.map_nhds_eq 1]
  exact hrange.mono fun y ⟨r, hr⟩ => ⟨r, by rw [← Units.val_pow_eq_pow_val, hr]⟩

private theorem isNorm_of_regular_mul_pow {F : Type u} [Field F] {E : Type v}
    [CommRing E] [Algebra F E] {σ : E ≃ₐ[F] E} {l n : ℕ} (hσ : IsCyclicAlgebra σ l)
    {s b : GeneralLinear n F} (hsb : Commute s b)
    (hreg : IsRegularSemisimple (s * b ^ l)) (hnorm : IsNorm σ l (s * b ^ l)) :
    IsNorm σ l s := by
  let : Module.Finite F E := hσ.1
  let : IsReduced E := hσ.2.2.1
  obtain ⟨δ, k, hk⟩ := hnorm
  let d := k⁻¹ * δ * entrywiseAut σ n k
  let f := baseChange F E n
  have hd : cyclicNorm σ l d = f (s * b ^ l) := by
    rw [cyclicNorm_twistedConj, hσ.pow_eq_one, entrywiseAut_one_apply]
    exact hk
  have hfix := entrywiseAut_cyclicNorm σ l d
  rw [hd, entrywiseAut_baseChange, hσ.pow_eq_one, entrywiseAut_one_apply] at hfix
  have hdc : Commute d (f (s * b ^ l)) := by
    calc
      d * f (s * b ^ l) = d * (d⁻¹ * f (s * b ^ l) * d) := congrArg (d * ·) hfix
      _ = f (s * b ^ l) * d := by group
  have hbc : Commute b (s * b ^ l) :=
    hsb.symm.mul_right ((Commute.refl b).pow_right l)
  have hdb : Commute d (f b⁻¹) :=
    commute_of_commute_baseChange hreg hdc (hbc.inv_left.map f)
  refine ⟨d * f b⁻¹, 1, ?_⟩
  simp only [inv_one, one_mul, mul_one]
  rw [cyclicNorm_mul_baseChange σ l d b⁻¹ hdb, hd, map_mul, map_pow, map_inv, inv_pow,
    mul_inv_cancel_right]

private theorem exists_pos_centralizer_mul_pow {F A : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [CharZero F] [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    {l : ℕ} (hl : 0 < l) (s : Aˣ) :
    ∃ ε > 0, ∀ z : Subalgebra.centralizer F ({s.val} : Set A), ‖(z : A)‖ < ε →
      ∃ b : Aˣ, Commute s b ∧ s.val + (z : A) = (s * b ^ l).val := by
  let C := Subalgebra.centralizer F ({s.val} : Set A)
  let : CompleteSpace C := FiniteDimensional.complete F C
  let m : C :=
    ⟨(s⁻¹ : Aˣ).val, (Subalgebra.mem_centralizer_iff F).mpr fun a ha =>
      (mem_singleton_iff.mp ha).symm ▸ ((Commute.refl s).inv_right.map (Units.coeHom A)).eq⟩
  have hm : s.val * (m : A) = 1 := s.mul_inv
  have hcont : Tendsto (fun z : C => 1 + m * z) (𝓝 0) (𝓝 1) := by
    have h : Continuous (fun z : C => 1 + m * z) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h₀ := h.continuousAt (x := 0)
    unfold ContinuousAt at h₀
    simpa only [mul_zero, add_zero] using h₀
  have hev := hcont.eventually (eventually_exists_unit_pow_eq (F := F) (R := C) hl)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨u, hu⟩ := hball (mem_ball_zero_iff.mpr hz)
  let b : Aˣ := Units.map C.val.toMonoidHom u
  have hb : (b ^ l : Aˣ).val = (1 + (m : A) * (z : A)) := by
    rw [← map_pow]
    exact congrArg (C.val : C → A) hu
  refine ⟨b, ?_, ?_⟩
  · change s * b = b * s
    apply Units.ext
    exact (Subalgebra.mem_centralizer_iff F).mp u.val.property s.val (mem_singleton _)
  · change s.val + (z : A) = s.val * (b ^ l : Aˣ).val
    rw [hb, mul_add, mul_one, ← mul_assoc, hm, one_mul]

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [LocallyCompactSpace F] [CharZero F] {E : Type v} [CommRing E] [Algebra F E]

/-- In a conjugation-invariant clopen matrix neighbourhood of a semisimple non-norm,
every regular semisimple invertible matrix is a non-norm. -/
theorem exists_clopen_neighborhood_regular_nonNorm
    {σ : E ≃ₐ[F] E} {l n : ℕ} [NeZero n] (hσ : IsCyclicAlgebra σ l)
    (s : GeneralLinear n F)
    (hs : (Algebra.lmul F (Matrix (Fin n) (Fin n) F) s.val).IsSemisimple)
    (hnot : ¬ IsNorm σ l s) :
    ∃ V : Set (Matrix (Fin n) (Fin n) F), IsClopen V ∧ s.val ∈ V ∧
      (∀ g : GeneralLinear n F, ∀ x ∈ V, conjugationHomeomorph g x ∈ V) ∧
      ∀ x : GeneralLinear n F, x.val ∈ V → IsRegularSemisimple x → ¬ IsNorm σ l x := by
  obtain ⟨ε, hε, hpow⟩ := exists_pos_centralizer_mul_pow (F := F) hσ.pos s
  obtain ⟨V, hV, hsV, hVconj, hslice⟩ :=
    exists_clopen_neighborhood_conjugate_into_slice s.val hs hε
  refine ⟨V, hV, hsV, hVconj, fun x hx hxreg hxnorm => hnot ?_⟩
  obtain ⟨g, z, hz, hg⟩ := hslice _ hx
  obtain ⟨b, hsb, hb⟩ := hpow z hz
  have hgb : g * x * g⁻¹ = s * b ^ l := by
    apply Units.ext
    exact hg.trans hb
  have hreg : IsRegularSemisimple (s * b ^ l) := by
    rw [← hgb]
    simpa only [inv_inv] using (isRegularSemisimple_conj_iff g⁻¹ x).mpr hxreg
  have hnorm : IsNorm σ l (s * b ^ l) := by
    obtain ⟨δ, hδ⟩ := hxnorm
    rw [← hgb]
    simpa only [inv_one, one_mul, map_one, mul_one, inv_inv] using
      (show IsNorm σ l ((g⁻¹)⁻¹ * x * g⁻¹) from
        ⟨_, hδ.twistedConj hσ.pow_eq_one 1 g⁻¹⟩)
  exact isNorm_of_regular_mul_pow hσ hsb hreg hnorm

end Langlands.BaseChange
