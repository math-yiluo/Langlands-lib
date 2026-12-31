import Langlands.Stabilization.Local.WeightedPadic.ChamberClearing
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AnalyticWeightProof
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Laurent numerators by Taylor extraction on a real ray -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral TraceFormula.Ordinary.WeightedCharacter

universe v

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A finite Fourier sum on the torus with coefficients analytic in the ray parameter. -/
inductive RayPoly : (RealTorus Λ → ℝ → V) → Prop where
  | term (x : Λ) (a : ℝ → ℂ) (ha : AnalyticAt ℝ a 0) (u : V) :
      RayPoly (fun s t => (phase x s * a t) • u)
  | add {f g} : RayPoly f → RayPoly g → RayPoly (fun s t => f s t + g s t)

namespace RayPoly

variable {f g : RealTorus Λ → ℝ → V} {h : RealTorus Λ → ℝ → W}

theorem const (u : V) : RayPoly (Λ := Λ) (fun _ _ => u) := by
  simpa [phase] using (term (0 : Λ) (fun _ => 1) analyticAt_const u)

theorem sum {ι : Type*} {p : ι → RealTorus Λ → ℝ → V} {I : Finset ι}
    (hp : ∀ i ∈ I, RayPoly (p i)) : RayPoly (fun s t => ∑ i ∈ I, p i s t) := by
  induction I using Finset.induction_on with
  | empty => simpa using (const (Λ := Λ) (0 : V))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self _ _)).add (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem phase_sum (x y : Λ) (s : RealTorus Λ) : phase (x + y) s = phase x s * phase y s := by
  simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem pair (B : V →L[ℂ] W →L[ℂ] Y) (hf : RayPoly f) (hh : RayPoly h) :
    RayPoly (fun s t => B (f s t) (h s t)) := by
  induction hf with
  | add _ _ ih₁ ih₂ =>
    simp only [map_add, add_apply]
    exact ih₁.add ih₂
  | term x a ha u =>
    induction hh with
    | add _ _ ih₁ ih₂ =>
      simp only [map_add]
      exact ih₁.add ih₂
    | term y b hb w =>
      convert term (x + y) (fun t => a t * b t) (ha.mul hb) (B u w) using 1
      funext s t
      simp only [map_smul, smul_apply, smul_smul, phase_sum]
      ring_nf

theorem smul {d : RealTorus Λ → ℝ → ℂ} (hd : RayPoly d) (hf : RayPoly f) :
    RayPoly (fun s t => d s t • f s t) := pair (ContinuousLinearMap.lsmul ℂ ℂ) hd hf

theorem analytic (hf : RayPoly f) (s : RealTorus Λ) (L : StrongDual ℂ V) :
    AnalyticAt ℝ (fun t => L (f s t)) 0 := by
  induction hf with
  | term x a ha u =>
    simp only [map_smul, smul_eq_mul]
    exact (analyticAt_const.mul ha).mul analyticAt_const
  | add _ _ ih₁ ih₂ =>
    simp only [map_add]
    exact ih₁.add ih₂

private theorem eval_single (s : RealTorus Λ) (x : Λ) (u : V) :
    laurent (Finsupp.single x u) (fun y => phase y s) = phase x s • u :=
  Finsupp.sum_single_index (h := fun y w => phase y s • w) (smul_zero _)

private theorem eval_add (s : RealTorus Λ) (p q : Λ →₀ V) :
    laurent (p + q) (fun x => phase x s) =
      laurent p (fun x => phase x s) + laurent q (fun x => phase x s) :=
  Finsupp.sum_add_index' (h := fun x u => phase x s • u) (fun _ => smul_zero _)
    (fun _ _ _ => smul_add _ _ _)

theorem eval (hf : RayPoly f) : ∃ p : Λ →₀ V, ∀ s, laurent p (fun x => phase x s) = f s 0 := by
  induction hf with
  | term x a ha u =>
    exact ⟨Finsupp.single x (a 0 • u), fun s => by rw [eval_single, smul_smul]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    exact ⟨p + q, fun s => by rw [eval_add, hp, hq]⟩

theorem coeff (hf : RayPoly f) (k : ℕ) : ∃ p : Λ →₀ V, ∀ s (L : StrongDual ℂ V),
    L (laurent p (fun x => phase x s)) =
      (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun t => L (f s t)) 0 := by
  induction hf with
  | term x a ha u =>
    refine ⟨Finsupp.single x (((k.factorial : ℝ)⁻¹ • iteratedDeriv k a 0) • u), ?_⟩
    intro s L
    simp only [eval_single, map_smul, smul_eq_mul, iteratedDeriv_mul_const_field,
      iteratedDeriv_const_mul_field, Complex.real_smul]
    ring
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨p + q, fun s L => ?_⟩
    simp only [eval_add, map_add, hp, hq]
    rw [iteratedDeriv_fun_add (h₁.analytic s L).contDiffAt (h₂.analytic s L).contDiffAt, smul_add]

end RayPoly

/-- A Laurent fraction along the ray, with denominator a unit at ray parameter
zero for every torus point. The identity only concerns germs at points of `S`. -/
def RayFraction (S : Set (RealTorus Λ)) (f : RealTorus Λ → ℝ → V) : Prop :=
  ∃ (p : RealTorus Λ → ℝ → V) (q : RealTorus Λ → ℝ → ℂ), RayPoly p ∧ RayPoly q ∧
    (∀ s, q s 0 ≠ 0) ∧ ∀ s ∈ S, ∀ᶠ t in 𝓝 (0 : ℝ), p s t = q s t • f s t

namespace RayFraction

variable {S : Set (RealTorus Λ)} {f g : RealTorus Λ → ℝ → V} {h : RealTorus Λ → ℝ → W}

theorem const (u : V) : RayFraction S (fun _ _ => u) :=
  ⟨_, _, RayPoly.const u, RayPoly.const 1, fun _ => one_ne_zero, fun _ _ => by simp⟩

theorem add (hf : RayFraction S f) (hg : RayFraction S g) :
    RayFraction S (fun s t => f s t + g s t) := by
  obtain ⟨p, q, hp, hq, hn, he⟩ := hf
  obtain ⟨a, b, ha, hb, hm, hd⟩ := hg
  refine ⟨_, _, (hb.smul hp).add (hq.smul ha), hq.smul hb,
    fun s => mul_ne_zero (hn s) (hm s), fun s hs => ?_⟩
  filter_upwards [he s hs, hd s hs] with t ht ht'
  rw [ht, ht', smul_add, smul_eq_mul, smul_smul, smul_smul, mul_comm (b s t)]

theorem sum {ι : Type*} {p : ι → RealTorus Λ → ℝ → V} {I : Finset ι}
    (hp : ∀ i ∈ I, RayFraction S (p i)) : RayFraction S (fun s t => ∑ i ∈ I, p i s t) := by
  induction I using Finset.induction_on with
  | empty => simpa using (const (S := S) (0 : V))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i (Finset.mem_insert_self _ _)).add (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

theorem pair (B : V →L[ℂ] W →L[ℂ] Y) (hf : RayFraction S f) (hh : RayFraction S h) :
    RayFraction S (fun s t => B (f s t) (h s t)) := by
  obtain ⟨p, q, hp, hq, hn, he⟩ := hf
  obtain ⟨a, b, ha, hb, hm, hd⟩ := hh
  refine ⟨_, _, RayPoly.pair B hp ha, hq.smul hb, fun s => mul_ne_zero (hn s) (hm s),
    fun s hs => ?_⟩
  filter_upwards [he s hs, hd s hs] with t ht ht'
  rw [ht, ht', map_smul B, smul_apply, map_smul, smul_smul, smul_eq_mul]

theorem smul {d : RealTorus Λ → ℝ → ℂ} (hd : RayFraction S d) (hf : RayFraction S f) :
    RayFraction S (fun s t => d s t • f s t) := pair (ContinuousLinearMap.lsmul ℂ ℂ) hd hf

private theorem shifted (p : Λ →₀ V) {δ : ℝ → RealTorus Λ}
    (ha : ∀ x, AnalyticAt ℝ (fun t => phase x (δ t)) 0) :
    RayPoly (fun s t => laurent p (fun x => phase x (s + δ t))) := by
  simp only [laurent, Finsupp.sum, phase_add]
  exact RayPoly.sum (p := fun x s t => (phase x s * phase x (δ t)) • p x)
    fun x _ => RayPoly.term x _ (ha x) _

theorem shift {u : RealTorus Λ → V} (hu : PoleFreeOn S u) (ho : IsOpen S)
    {δ : ℝ → RealTorus Λ} (hd : Tendsto δ (𝓝 0) (𝓝 0))
    (ha : ∀ x, AnalyticAt ℝ (fun t => phase x (δ t)) 0) :
    RayFraction S (fun s t => u (s + δ t)) := by
  obtain ⟨p, q, hn, he⟩ := hu
  refine ⟨_, _, shifted p ha, shifted q ha, fun s => hn _, fun s hs => ?_⟩
  have ht : Tendsto (fun t => s + δ t) (𝓝 0) (𝓝 (s + 0)) := tendsto_const_nhds.add hd
  rw [add_zero] at ht
  filter_upwards [ht (ho.mem_nhds hs)] with t h
  exact he _ h

theorem fixed {u : RealTorus Λ → V} (hu : PoleFreeOn S u) (ho : IsOpen S) :
    RayFraction S (fun s _ => u s) := by
  simpa only [add_zero] using shift hu ho (δ := fun _ => 0) tendsto_const_nhds
    (fun _ => analyticAt_const)

/-- Clearing the denominator before taking the Taylor coefficient avoids
differentiating a rational function with values in a space of operators. -/
theorem extract (hf : RayFraction S f) (k : ℕ) (z : RealTorus Λ → V)
    (hz : ∀ s ∈ S, ∀ L : StrongDual ℂ V,
      Tendsto (fun t : ℝ => (t ^ k)⁻¹ • L (f s t)) (𝓝[≠] 0) (𝓝 (L (z s)))) :
    PoleFreeOn S z := by
  obtain ⟨p, q, hp, hq, hn, he⟩ := hf
  obtain ⟨P, hP⟩ := hp.coeff k
  obtain ⟨Q, hQ⟩ := hq.eval
  refine ⟨P, Q, fun s => by rw [hQ]; exact hn s, fun s hs => ?_⟩
  rw [hQ]
  suffices H : ∀ L : StrongDual ℂ V, L (laurent P (fun x => phase x s)) = L (q s 0 • z s) by
    obtain ⟨L, -, hL⟩ := exists_dual_vector'' ℂ (laurent P (fun x => phase x s) - q s 0 • z s)
    rw [map_sub, H L, sub_self] at hL
    exact sub_eq_zero.mp (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hL.symm))
  intro L
  rw [hP, map_smul, smul_eq_mul]
  symm
  apply coefficient_of_tendsto (hp.analytic s L)
  have hc : ContinuousAt (q s) 0 := (hq.analytic s (ContinuousLinearMap.id ℂ ℂ)).continuousAt
  apply ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul (hz s hs L)).congr'
  filter_upwards [(he s hs).filter_mono nhdsWithin_le_nhds] with t ht
  simp only [ht, map_smul, smul_eq_mul, Complex.real_smul]
  ring

end RayFraction

theorem PoleFreeOn.sum {S : Set (RealTorus Λ)} (ho : IsOpen S)
    {ι : Type*} {p : ι → RealTorus Λ → V} {I : Finset ι}
    (hp : ∀ i ∈ I, PoleFreeOn S (p i)) : PoleFreeOn S (fun s => ∑ i ∈ I, p i s) := by
  have h := RayFraction.sum (p := fun i s _ => p i s) (I := I)
    (fun i hi => RayFraction.fixed (hp i hi) ho)
  apply h.extract 0
  intro s _ L
  simpa only [pow_zero, inv_one, one_smul] using
    (tendsto_const_nhds (x := L (∑ i ∈ I, p i s)) (f := 𝓝[≠] (0 : ℝ)))

end Langlands.Stabilization.Local.WeightedPadic
