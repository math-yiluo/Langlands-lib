import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Taking limits of separated fractions in a displacement variable -/

noncomputable section
open Classical Filter
open scoped Topology

namespace Langlands.Stabilization.Local.WeightedPadic.FaceLaurent
open Spectral

universe v r

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E} {Y : Type r}

/-- Finite sums in which the coefficients of the phases may be arbitrary functions. -/
inductive Separated : (RealTorus Λ → Y → ℂ) → Prop
  | term (x : Λ) (g : Y → ℂ) : Separated (fun s y => phase x s * g y)
  | add {f g : RealTorus Λ → Y → ℂ} : Separated f → Separated g →
      Separated (fun s y => f s y + g s y)

variable {f g : RealTorus Λ → Y → ℂ}

theorem Separated.coeff (g : Y → ℂ) : Separated (Λ := Λ) (fun _ y => g y) := by
  simpa [phase] using Separated.term (0 : Λ) g

private theorem product_term (x : Λ) (k : Y → ℂ) (hg : Separated g) :
    Separated (fun s y => phase x s * k y * g s y) := by
  induction hg with
  | term z h =>
    have hx (s : RealTorus Λ) : phase (x + z) s = phase x s * phase z s := by
      simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    convert Separated.term (x + z) (fun y => k y * h y) using 1
    funext s y
    rw [hx]
    ring
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik

theorem Separated.mul (hf : Separated f) (hg : Separated g) :
    Separated (fun s y => f s y * g s y) := by
  induction hf with
  | term x k => exact product_term x k hg
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik

/-- Apply a linear functional in the second variable, even if some of the individual
coefficient functions are singular. -/
theorem Separated.apply (hf : Separated f) (l : (Y → ℂ) →ₗ[ℂ] ℂ) :
    ∃ p : Λ →₀ ℂ, ∀ s, l (f s) = laurent p (fun x => phase x s) := by
  have he (p : Λ →₀ ℂ) (s : RealTorus Λ) : laurent p (fun x => phase x s) =
      Finsupp.linearCombination ℂ (fun x => phase x s) p := by
    simp only [laurent, Finsupp.linearCombination_apply, smul_eq_mul, mul_comm]
  simp only [he]
  induction hf with
  | term x k =>
    refine ⟨Finsupp.single x (l k), fun s => ?_⟩
    change l (phase x s • k) = _
    rw [map_smul, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, mul_comm]
  | @add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    refine ⟨p + q, fun s => ?_⟩
    change l (f s + g s) = _
    rw [map_add, map_add, hp, hq]

/-- Algebraically extend the limit on the subspace of convergent functions. -/
theorem extend_limit (l : Filter Y) [l.NeBot] :
    ∃ L : (Y → ℂ) →ₗ[ℂ] ℂ, ∀ (u : Y → ℂ) z, Tendsto u l (𝓝 z) → L u = z := by
  let V : Submodule ℂ (Y → ℂ) :=
    { carrier := {u | ∃ z, Tendsto u l (𝓝 z)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := by
        rintro u v ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, ha.add hb⟩
      smul_mem' := by
        rintro c u ⟨a, ha⟩
        exact ⟨c * a, ha.const_mul c⟩ }
  have ht (u : V) : Tendsto u.val l (𝓝 (limUnder l u.val)) := by
    obtain ⟨z, hz⟩ := u.property
    rwa [hz.limUnder_eq]
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun u => limUnder l u.val
      map_add' := fun u v => tendsto_nhds_unique (ht (u + v)) ((ht u).add (ht v))
      map_smul' := fun c u => tendsto_nhds_unique (ht (c • u)) ((ht u).const_smul c) }
  obtain ⟨F, hF⟩ := L.exists_extend
  refine ⟨F, fun u z hu => ?_⟩
  change (F.comp V.subtype) ⟨u, z, hu⟩ = z
  rw [hF]
  exact hu.limUnder_eq

variable [Zero Y] [TopologicalSpace Y] {S : Set (RealTorus Λ)}

/-- One common separated denominator. Only its germ needs to be regular, and
agreement with the quotient is required separately near zero for each parameter. -/
def Fraction (S : Set (RealTorus Λ)) (f : RealTorus Λ → Y → ℂ) : Prop :=
  ∃ n d : RealTorus Λ → Y → ℂ, Separated n ∧ Separated d ∧ ∀ s ∈ S,
    ContinuousAt (d s) 0 ∧ d s 0 ≠ 0 ∧ ∀ᶠ y in 𝓝 0, f s y * d s y = n s y

theorem Separated.fraction (hf : Separated f) : Fraction S f :=
  ⟨f, fun _ _ => 1, hf, .coeff _, fun _ _ =>
    ⟨continuousAt_const, one_ne_zero, Eventually.of_forall fun _ => mul_one _⟩⟩

namespace Fraction

theorem coeff (k : Y → ℂ) : Fraction S (fun _ y => k y) := (Separated.coeff _).fraction

theorem const (a : ℂ) : Fraction (Y := Y) S (fun _ _ => a) := coeff _

theorem phase_term (x : Λ) : Fraction (Y := Y) S (fun s _ => phase x s) := by
  simpa only [mul_one] using (Separated.term x (fun _ : Y => 1)).fraction (S := S)

theorem add (hf : Fraction S f) (hg : Fraction S g) :
    Fraction S (fun s y => f s y + g s y) := by
  obtain ⟨n, d, hn, hd, he⟩ := hf
  obtain ⟨m, b, hm, hb, hk⟩ := hg
  refine ⟨_, _, (hn.mul hb).add (hm.mul hd), hd.mul hb, fun s hs => ?_⟩
  obtain ⟨hc, hx, hf⟩ := he s hs
  obtain ⟨hc', hx', hg⟩ := hk s hs
  refine ⟨hc.mul hc', mul_ne_zero hx hx', ?_⟩
  filter_upwards [hf, hg] with y h k
  rw [← h, ← k]
  ring

theorem mul (hf : Fraction S f) (hg : Fraction S g) :
    Fraction S (fun s y => f s y * g s y) := by
  obtain ⟨n, d, hn, hd, he⟩ := hf
  obtain ⟨m, b, hm, hb, hk⟩ := hg
  refine ⟨_, _, hn.mul hm, hd.mul hb, fun s hs => ?_⟩
  obtain ⟨hc, hx, hf⟩ := he s hs
  obtain ⟨hc', hx', hg⟩ := hk s hs
  refine ⟨hc.mul hc', mul_ne_zero hx hx', ?_⟩
  filter_upwards [hf, hg] with y h k
  rw [← h, ← k]
  ring

theorem inv (hf : Fraction S f) (hc : ∀ s ∈ S, ContinuousAt (f s) 0)
    (hz : ∀ s ∈ S, f s 0 ≠ 0) : Fraction S (fun s y => (f s y)⁻¹) := by
  obtain ⟨n, d, hn, hd, he⟩ := hf
  refine ⟨d, n, hd, hn, fun s hs => ?_⟩
  obtain ⟨hk, hx, h⟩ := he s hs
  refine ⟨((hc s hs).mul hk).congr h, ?_, ?_⟩
  · rw [← h.self_of_nhds]
    exact mul_ne_zero (hz s hs) hx
  filter_upwards [h, (hc s hs).eventually_ne (hz s hs)] with y hy hne
  rw [← hy, inv_mul_cancel_left₀ hne]

theorem sum {ι : Type*} (A : Finset ι) (u : ι → RealTorus Λ → Y → ℂ)
    (hu : ∀ i ∈ A, Fraction S (u i)) : Fraction S (fun s y => ∑ i ∈ A, u i s y) := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (A : Finset ι) (u : ι → RealTorus Λ → Y → ℂ)
    (hu : ∀ i ∈ A, Fraction S (u i)) : Fraction S (fun s y => ∏ i ∈ A, u i s y) := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i A hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).mul (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- The theta-divided sum need only converge as a whole. -/
theorem limit (hf : Fraction S f) (l : Filter Y) [l.NeBot] (hl : l ≤ 𝓝 0)
    (w : RealTorus Λ → ℂ) (hw : ∀ s ∈ S, Tendsto (f s) l (𝓝 (w s))) :
    ContinuousOn w S ∧ ∃ p q : Λ →₀ ℂ, ∀ s ∈ S, laurent q (fun x => phase x s) ≠ 0 ∧
      w s = (laurent q (fun x => phase x s))⁻¹ * laurent p (fun x => phase x s) := by
  obtain ⟨n, d, hn, hd, he⟩ := hf
  obtain ⟨L, hL⟩ := extend_limit l
  obtain ⟨p, hp⟩ := hn.apply L
  obtain ⟨q, hq⟩ := hd.apply (LinearMap.proj 0)
  let ev := fun (a : Λ →₀ ℂ) (s : RealTorus Λ) => laurent a (fun x => phase x s)
  have hc (a) : Continuous (ev a) :=
    continuous_finsetSum _ fun x _ => (phase_continuous x).smul continuous_const
  have hr (s) (hs : s ∈ S) : ev q s ≠ 0 ∧ w s = (ev q s)⁻¹ * ev p s := by
    obtain ⟨hc, hz, h⟩ := he s hs
    have hq' : d s 0 = ev q s := hq s
    have hp' : L (n s) = ev p s := hp s
    have ht : Tendsto (n s) l (𝓝 (w s * d s 0)) :=
      ((hw s hs).mul (hc.tendsto.mono_left hl)).congr' (h.filter_mono hl)
    rw [← hq', ← hp', hL _ _ ht, mul_comm (w s), inv_mul_cancel_left₀ hz]
    exact ⟨hz, rfl⟩
  refine ⟨?_, p, q, hr⟩
  exact (((hc q).continuousOn.inv₀ (fun s hs => (hr s hs).1)).mul
    (hc p).continuousOn).congr fun s hs => (hr s hs).2

end Fraction
end Langlands.Stabilization.Local.WeightedPadic.FaceLaurent
