import Langlands.Stabilization.Local.WeightedPadic.TwistIdentity
import Langlands.Stabilization.Local.SpectralMeasureProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Laurent polynomials on complex twists and the imaginary torus -/

noncomputable section
open Classical Filter Topology
open scoped Real

namespace Langlands.Stabilization.Local.WeightedPadic.TwistPolynomial
open Spectral

universe v w
variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

attribute [scoped instance] ComplexTwist.topology

section
omit [Module ℝ E]

theorem continuous_twist (x : Λ) : Continuous (fun z : ComplexTwist Λ => twistValues z x) :=
  (continuous_apply x).comp (show Continuous (@twistValues E _ Λ) from continuous_induced_dom)

@[simp] theorem val_zero (z : ComplexTwist Λ) : twistValues z 0 = 1 := by
  change ((z 1 : ℂˣ) : ℂ) = 1
  rw [map_one, Units.val_one]

theorem val_ne (z : ComplexTwist Λ) (x : Λ) : twistValues z x ≠ 0 := Units.ne_zero _

theorem val_add (z : ComplexTwist Λ) (x y : Λ) :
    twistValues z (x + y) = twistValues z x * twistValues z y := by
  simp [twistValues]

theorem val_mul (z a : ComplexTwist Λ) (x : Λ) :
    twistValues (z * a) x = twistValues z x * twistValues a x := rfl

end

export ComplexTwist (unitary)

@[simp] theorem val_unitary (s : RealTorus Λ) (x : Λ) : twistValues (unitary s) x = phase x s := rfl

@[simp] theorem unitary_zero : unitary (0 : RealTorus Λ) = 1 := by
  ext x
  change phase x (0 : RealTorus Λ) = 1
  rw [show (0 : RealTorus Λ) = QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ) from rfl, phase_mk]
  simp

omit [Module ℝ E] in
theorem continuous_mul_const (z : ComplexTwist Λ) : Continuous (fun a : ComplexTwist Λ => a * z) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun x => (continuous_twist x).mul continuous_const

theorem continuous_translate (z : ComplexTwist Λ) : Continuous (fun s : RealTorus Λ => z * unitary s) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun x => continuous_const.mul (phase_continuous x)

theorem phase_separates {x y : Λ} (hne : x ≠ y) {S : Set (RealTorus Λ)} (hs : S ∈ 𝓝 0) :
    ∃ t ∈ S, phase x t ≠ phase y t := by
  have hd : (x : E) - y ≠ 0 := sub_ne_zero.mpr (mt Subtype.ext hne)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  let q : ℝ → RealTorus Λ := fun t => QuotientAddGroup.mk (t • l)
  have hq : Continuous q := by
    refine QuotientAddGroup.continuous_mk.comp ?_
    apply continuous_induced_rng.mpr
    exact continuous_pi fun z => continuous_id.mul continuous_const
  have h0 : q 0 = 0 := by simp [q]
  have hlim : Tendsto (fun n : ℕ => q ((n : ℝ)⁻¹ * π)) atTop (𝓝 0) := by
    have h := (hq.tendsto _).comp (tendsto_inv_atTop_nhds_zero_nat.mul_const π)
    simpa only [zero_mul, h0, Function.comp_def] using h
  obtain ⟨n, hn, hn0⟩ := ((hlim.eventually hs).and (eventually_gt_atTop 0)).exists
  refine ⟨_, hn, fun he => ?_⟩
  have h : phase (x - y) (q ((n : ℝ)⁻¹ * π)) = 1 := by
    change twistValues (unitary _) (x-y) = 1
    apply mul_right_cancel₀ (val_ne (unitary (q ((n : ℝ)⁻¹ * π))) y)
    rw [← val_add, sub_add_cancel, one_mul]
    exact he
  rw [show q _ = QuotientAddGroup.mk _ from rfl, phase_mk, AddSubgroup.coe_sub,
    LinearMap.smul_apply, hl, smul_eq_mul, mul_one] at h
  have hpow := congrArg (fun c : ℂ => c ^ n) h
  rw [← Complex.exp_nat_mul, one_pow, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (show (n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hn0.ne'),
    one_mul, Complex.exp_pi_mul_I] at hpow
  norm_num at hpow

/-- Uniqueness of coefficients uses translations only inside a neighbourhood of zero. -/
theorem phase_coeff (S : Finset Λ) (c : Λ → V)
    (h : ∀ᶠ t : RealTorus Λ in 𝓝 0, ∑ x ∈ S, phase x t • c x = 0) :
    ∀ x ∈ S, c x = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    have rest (x : Λ) (hx : x ∈ S) : c x = 0 := by
      obtain ⟨u, hu, hne⟩ := phase_separates (show x ≠ a by rintro rfl; contradiction)
        (show {u | ∀ᶠ t in 𝓝 u, ∑ y ∈ insert a S, phase y t • c y = 0} ∈ 𝓝 (0 : RealTorus Λ) from h.eventually_nhds)
      have hu' : ∀ᶠ t : RealTorus Λ in 𝓝 0, ∑ y ∈ insert a S, phase y (t+u) • c y = 0 := by
        have hh : Tendsto (fun t => t+u) (𝓝 (0 : RealTorus Λ)) (𝓝 u) := by
          simpa only [zero_add] using (show Continuous (fun t : RealTorus Λ => t + u) by fun_prop).tendsto 0
        -- Use the interior of the set of allowed translates.
        exact hh.eventually (show ∀ᶠ t in 𝓝 u, ∑ y ∈ insert a S, phase y t • c y = 0 from hu)
      let d (y : Λ) := (phase y u - phase a u) • c y
      have hd : ∀ᶠ t : RealTorus Λ in 𝓝 0, ∑ y ∈ S, phase y t • d y = 0 := by
        filter_upwards [h, hu'] with t ht ht'
        calc
          _ = ∑ y ∈ insert a S, phase y t • d y := by rw [Finset.sum_insert ha]; simp [d]
          _ = (∑ y ∈ insert a S, phase y (t+u) • c y) -
              phase a u • ∑ y ∈ insert a S, phase y t • c y := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro y _
            simp only [d, phase_add, smul_smul, smul_sub, sub_smul, mul_comm (phase a u)]
          _ = 0 := by rw [ht, ht', smul_zero, sub_zero]
      exact (smul_eq_zero.mp (ih d hd x hx)).resolve_left (sub_ne_zero.mpr hne)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨t, ht⟩ := h.exists
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun y hy => by rw [rest y hy, smul_zero]),
        add_zero] at ht
      exact (smul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)
    · exact rest x hx

/-- Complex twists are given the topology of pointwise convergence. -/
theorem coeff {p : Λ →₀ V} (z : ComplexTwist Λ)
    (h : ∀ᶠ a in 𝓝 z, laurent p (twistValues a) = 0) : p = 0 := by
  have ht := (continuous_translate z).tendsto 0
  rw [unitary_zero, show z * (1 : ComplexTwist Λ) = z from mul_one z] at ht
  have hp := ht.eventually h
  have hz : ∀ᶠ t : RealTorus Λ in 𝓝 0,
      ∑ x ∈ p.support, phase x t • (twistValues z x • p x) = 0 := by
    filter_upwards [hp] with t he
    rwa [show (∑ x ∈ p.support, phase x t • (twistValues z x • p x)) =
      laurent p (twistValues (z * unitary t)) by
        apply Finset.sum_congr rfl
        intro x _
        rw [smul_smul, mul_comm]; rfl]
  ext x
  by_contra hne
  have h' := phase_coeff _ _ hz x (Finsupp.mem_support_iff.mpr hne)
  exact hne ((smul_eq_zero.mp h').resolve_left (val_ne z x))

theorem coeff_imaginary {p : Λ →₀ V} (s : RealTorus Λ)
    (h : ∀ᶠ t in 𝓝 s, laurent p (fun x => phase x t) = 0) : p = 0 := by
  have ht := (show Continuous (fun t : RealTorus Λ => t + s) by fun_prop).tendsto 0
  rw [zero_add] at ht
  have hz : ∀ᶠ t : RealTorus Λ in 𝓝 0,
      ∑ x ∈ p.support, phase x t • (phase x s • p x) = 0 := by
    filter_upwards [ht.eventually h] with t he
    simpa only [laurent, Finsupp.sum, phase_add, smul_smul] using he
  ext x
  by_contra hne
  have h' := phase_coeff _ _ hz x (Finsupp.mem_support_iff.mpr hne)
  exact hne ((smul_eq_zero.mp h').resolve_left (Complex.exp_ne_zero _))

theorem dense {p : Λ →₀ V} (hp : p ≠ 0) :
    Dense {z : ComplexTwist Λ | laurent p (twistValues z) ≠ 0} := by
  intro z
  rw [mem_closure_iff_frequently]
  exact fun h => hp (coeff z (by simpa only [Set.mem_ofPred, not_not] using h))

theorem dense_imaginary {p : Λ →₀ V} (hp : p ≠ 0) :
    Dense {s : RealTorus Λ | laurent p (fun x => phase x s) ≠ 0} := by
  intro s
  rw [mem_closure_iff_frequently]
  exact fun h => hp (coeff_imaginary s (by simpa only [Set.mem_ofPred, not_not] using h))

section
omit [Module ℝ E]

theorem continuous_laurent [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (p : Λ →₀ V) : Continuous (fun z : ComplexTwist Λ => laurent p (twistValues z)) :=
  continuous_finsetSum _ fun x _ => (continuous_twist x).smul continuous_const

/-- The space of functions with finite Laurent support. -/
def FiniteExpansion (f : ComplexTwist Λ → V) : Prop :=
  ∃ p : Λ →₀ V, ∀ z, f z = laurent p (twistValues z)

theorem FiniteExpansion.term (x : Λ) (v : V) :
    FiniteExpansion (fun z : ComplexTwist Λ => twistValues z x • v) := by
  refine ⟨Finsupp.single x v, fun z => ?_⟩
  simp [laurent]

theorem FiniteExpansion.add {f g : ComplexTwist Λ → V} (hf : FiniteExpansion f)
    (hg : FiniteExpansion g) : FiniteExpansion (fun z => f z + g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p + q, fun z => ?_⟩
  dsimp only
  rw [hp, hq, laurent, laurent, laurent, Finsupp.sum_add_index' (by simp) (by simp [smul_add])]

theorem FiniteExpansion.sum {ι : Type*} (s : Finset ι) (f : ι → ComplexTwist Λ → V)
    (hf : ∀ i ∈ s, FiniteExpansion (f i)) : FiniteExpansion (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [laurent]⟩
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem FiniteExpansion.smul {f : ComplexTwist Λ → ℂ} {g : ComplexTwist Λ → V}
    (hf : FiniteExpansion f) (hg : FiniteExpansion g) : FiniteExpansion (fun z => f z • g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  simp_rw [hp, hq, laurent, Finsupp.sum, Finset.sum_smul, Finset.smul_sum]
  refine FiniteExpansion.sum _ _ (fun x _ => FiniteExpansion.sum _ _ (fun y _ => ?_))
  convert FiniteExpansion.term (x+y) (p x • q y) using 1
  funext z
  simp only [val_add, smul_smul, smul_eq_mul]
  rw [mul_right_comm]

end

theorem FiniteExpansion.eq_of_eventually {f g : ComplexTwist Λ → V}
    (hf : FiniteExpansion f) (hg : FiniteExpansion g) (z : ComplexTwist Λ)
    (he : ∀ᶠ a in 𝓝 z, f a = g a) : ∀ a, f a = g a := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  suffices p - q = 0 by intro a; rw [hp, hq, sub_eq_zero.mp this]
  apply coeff z
  filter_upwards [he] with a ha
  rw [sub_eq_add_neg, laurent, Finsupp.sum_add_index' (by simp) (by simp [smul_add])]
  rw [hp, hq] at ha
  change laurent p _ + _ = _
  rw [ha, Finsupp.sum_neg_index (by simp)]
  simp [laurent, Finsupp.sum]

section
variable {B : Type*} [AddCommGroup B] {Γ : AddSubgroup B}
    (ρ : Λ →+ Γ) (a : Λ)
omit [Module ℝ E]

/-- Keep one projected degree and translate the selected support to the kernel. -/
def slice (p : Λ →₀ V) : Λ →₀ V :=
  Finsupp.mapDomain (· - a) (p.filter (fun x => ρ x = ρ a))

omit [Module ℂ V] in
theorem slice_support (p : Λ →₀ V) (x : Λ) (hx : x ∈ (slice ρ a p).support) : ρ x = 0 := by
  have h := Finsupp.mem_support_iff.mp hx
  unfold slice at h
  obtain ⟨y, hy, rfl⟩ := not_not.mp (mt Finsupp.mapDomain_of_notMem_image_support h)
  have hy' := (Finset.mem_filter.mp hy).2
  exact (map_sub ρ y a).trans (sub_eq_zero.mpr hy')

omit [Module ℂ V] in
theorem slice_nonzero {p : Λ →₀ V} (ha : p a ≠ 0) : slice ρ a p ≠ 0 := by
  intro h
  have hh := Finsupp.mapDomain_apply_of_injective (f := fun x => x - a)
    (fun _ _ hxy => sub_left_inj.mp hxy) (p.filter (fun x => ρ x = ρ a)) a
  change slice ρ a p (a-a) = _ at hh
  simp only [h, Finsupp.zero_apply, Finsupp.filter_apply, ↓reduceIte] at hh
  exact ha hh.symm

theorem slice_eval (p : Λ →₀ V) (z : ComplexTwist Λ) :
    twistValues z a • laurent (slice ρ a p) (twistValues z) =
      ∑ x ∈ p.support with ρ x = ρ a, twistValues z x • p x := by
  rw [slice, laurent, Finsupp.sum_mapDomain_index (by simp) (by simp [smul_add]),
    Finsupp.sum_filter_index, Finsupp.support_filter, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_smul, ← val_add, add_sub_cancel]

end

section
variable {B : Type*} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    (ρ : Λ →+ Γ) (τ : RealTorus Γ →+ RealTorus Λ)

private theorem regroup (p : Λ →₀ V) (z : ComplexTwist Λ) (t : RealTorus Γ)
    (hτ : DualProjection ρ τ) (S : Finset Γ) (hs : ∀ x ∈ p.support, ρ x ∈ S) :
    (∑ y ∈ S, phase y t • ∑ x ∈ p.support with ρ x = y, twistValues z x • p x) =
      laurent p (twistValues (z * unitary (τ t))) := by
  unfold laurent Finsupp.sum
  rw [← Finset.sum_fiberwise_of_maps_to hs (fun x => twistValues (z * unitary (τ t)) x • p x)]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [smul_smul, val_mul, val_unitary, hτ, (Finset.mem_filter.mp hx).2, mul_comm]

/-- Compare projected degrees in an identity on the imaginary translates of one twist. -/
theorem slice_identity (hτ : DualProjection ρ τ) (a : Λ) (p : Λ →₀ V) (d : Λ →₀ ℂ)
    (z : ComplexTwist Λ) (v : V)
    (h : ∀ᶠ t : RealTorus Γ in 𝓝 0, laurent p (twistValues (z * unitary (τ t))) =
      laurent d (twistValues (z * unitary (τ t))) • v) :
    laurent (slice ρ a p) (twistValues z) = laurent (slice ρ a d) (twistValues z) • v := by
  let S := insert (ρ a) ((p.support ∪ d.support).image ρ)
  have hp (x : Λ) (hx : x ∈ p.support) : ρ x ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))
  have hd (x : Λ) (hx : x ∈ d.support) : ρ x ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))
  let c (y : Γ) := (∑ x ∈ p.support with ρ x = y, twistValues z x • p x) -
    (∑ x ∈ d.support with ρ x = y, twistValues z x • d x) • v
  have hc : ∀ᶠ t : RealTorus Γ in 𝓝 0, ∑ y ∈ S, phase y t • c y = 0 := by
    filter_upwards [h] with t ht
    simp only [c, smul_sub, Finset.sum_sub_distrib, smul_smul]
    have he := regroup ρ τ d z t hτ S hd
    rw [← regroup ρ τ p z t hτ S hp, ← he] at ht
    rw [Finset.sum_smul] at ht
    simp only [smul_eq_mul] at ht ⊢
    exact sub_eq_zero.mpr ht
  have he := sub_eq_zero.mp (phase_coeff S c hc (ρ a) (Finset.mem_insert_self ..))
  apply smul_right_injective _ (val_ne z a)
  dsimp only
  rw [slice_eval, ← smul_assoc, slice_eval]
  exact he

end

theorem continuous_imaginary [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (p : Λ →₀ V) : Continuous (fun s : RealTorus Λ => laurent p (fun x => phase x s)) :=
  continuous_finsetSum _ fun x _ => (phase_continuous x).smul continuous_const

section
omit [Module ℝ E]

theorem FiniteExpansion.of_laurent (p : Λ →₀ V) :
    FiniteExpansion (fun z : ComplexTwist Λ => laurent p (twistValues z)) := ⟨p, fun _ => rfl⟩

theorem FiniteExpansion.const (v : V) : FiniteExpansion (fun _ : ComplexTwist Λ => v) := by
  simpa only [val_zero, one_smul] using (FiniteExpansion.term (Λ := Λ) 0 v)

theorem FiniteExpansion.map {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f : ComplexTwist Λ → V} (hf : FiniteExpansion f) (T : V →ₗ[ℂ] W) :
    FiniteExpansion (fun z => T (f z)) := by
  obtain ⟨p, hp⟩ := hf
  simp_rw [hp, laurent, Finsupp.sum, map_sum, map_smul]
  exact FiniteExpansion.sum _ _ (fun x _ => FiniteExpansion.term x (T (p x)))

end

end Langlands.Stabilization.Local.WeightedPadic.TwistPolynomial
