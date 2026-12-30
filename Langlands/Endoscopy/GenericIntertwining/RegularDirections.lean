import Langlands.Endoscopy.GenericIntertwining.GalleryRestriction

/-! # Regular real directions for the unramified family -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight ArthurNormalization

variable {ι : Type*} [Fintype ι]

namespace SameLeviFamily

private theorem punctured {d : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    {t : ℂ} (ht : d t ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0 := by
  by_contra hn
  have h : ∃ᶠ z in 𝓝[≠] (0 : ℂ), d z = 0 := hn
  exact ht (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const h) t)

private theorem real_punctured {d : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    {t : ℂ} (ht : d t ≠ 0) : ∀ᶠ (r : ℝ) in 𝓝[≠] (0 : ℝ), d (r : ℂ) ≠ 0 := by
  have h : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ _ => by simp_all
  exact h.eventually (punctured hd ht)

/-- Evaluate first on the complex line joining the real and imaginary parts
of a nonzero test point, then approach any prescribed real base point. -/
theorem dense_real_ne {d : (ι → ℂ) → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ)
    (hn : ∃ s, d s ≠ 0) : Dense {a : ι → ℝ | d (fun i => (a i : ℂ)) ≠ 0} := by
  obtain ⟨x, hx⟩ := hn
  let L (z : ℂ) (i : ι) : ℂ := (x i).re + (x i).im * z
  have hL : AnalyticOnNhd ℂ L Set.univ := fun _ _ =>
    analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hI : (d ∘ L) Complex.I ≠ 0 := by
    have h : L Complex.I = x := funext fun i => Complex.re_add_im (x i)
    rwa [Function.comp_apply, h]
  obtain ⟨r, hr⟩ := (real_punctured (hd.comp hL (Set.mapsTo_univ _ _)) hI).exists
  let a (i : ι) : ℝ := (x i).re + (x i).im * r
  rw [dense_iff_inter_open]
  rintro U hu ⟨b, hb⟩
  let c (t : ℝ) (i : ι) := b i + (a i - b i) * t
  let B (z : ℂ) (i : ι) : ℂ := b i + ((a i : ℂ) - b i) * z
  have hB : AnalyticOnNhd ℂ B Set.univ := fun _ _ =>
    analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have h₁ : (d ∘ B) 1 ≠ 0 := by
    have h : B 1 = L r := by ext i; simp [B, a, L]
    rwa [Function.comp_apply, h]
  have hU : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t ∈ U := by
    have hc : Continuous c := by unfold c; fun_prop
    exact (hc.continuousWithinAt.tendsto (s := {(0 : ℝ)}ᶜ)).eventually
      (hu.eventually_mem (by simpa [show c 0 = b by ext i; simp [c]] using hb))
  obtain ⟨t, ht, hn⟩ := (hU.and (real_punctured (hd.comp hB (Set.mapsTo_univ _ _)) h₁)).exists
  refine ⟨c t, ht, ?_⟩
  change d (fun i => (c t i : ℂ)) ≠ 0
  simpa only [Function.comp_apply, c, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, B]
    using hn

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {S : Set (LeviParabolic M)}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : (ι → ℂ) → Representation ℂ M V}
    {J : ∀ s, SameLeviFamily M (π s)}

/-- Conditions on a real direction imposed by the entire denominators of all
entries and by a finite set of block exponents. -/
def RegularDirection (K : Subgroup G) (S : Set (LeviParabolic M))
    (π : (ι → ℂ) → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    {n : ℕ} (wt : ι → Lattice n) (B : Finset (Weight n)) (a : ι → ℝ) : Prop :=
  CurveEntries K S π (fun z i => (a i : ℂ) * z) J ∧
    ∀ β ∈ B, blockExponent wt β (fun i => (a i : ℂ)) ≠ 0

private theorem dense_tests {α : Type*} [Countable α] (d : α → (ι → ℂ) → ℂ)
    (hd : ∀ j, AnalyticOnNhd ℂ (d j) Set.univ) (hn : ∀ j, ∃ s, d j s ≠ 0) :
    Dense {a : ι → ℝ | ∀ j, d j (fun i => (a i : ℂ)) ≠ 0} := by
  let O (j : α) := {a : ι → ℝ | d j (fun i => (a i : ℂ)) ≠ 0}
  have ho (j : α) : IsOpen (O j) := by
    have hc : Continuous (fun a : ι → ℝ => fun i => (a i : ℂ)) := by fun_prop
    exact isOpen_ne_fun ((hd j).continuous.comp hc) continuous_const
  have h : Dense (⋂ j, O j) := dense_iInter_of_isOpen ho fun j => dense_real_ne (hd j) (hn j)
  exact h.mono fun a ha j => Set.mem_iInter.mp ha j

/-- The same real line works for countably many ordered pairs and all the
specified weights. Each weight must see at least one twisting character. -/
theorem dense_regularDirection (hS : S.Countable) (h : SameLeviFamily.MeromorphicOn K S π J)
    (hf : ∀ P ∈ S, P.HasFlatExtensions K π)
    (hi : ∀ P ∈ S, ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val)
    {n : ℕ} {wt : ι → Lattice n} {B : Finset (Weight n)}
    (hw : ∀ β ∈ B, ∃ i, β (wt i) ≠ 0) : Dense {a | RegularDirection K S π J wt B a} := by
  let := hS.to_subtype
  choose d hd hn he using fun j : S × S => h j.1 j.1.2 j.2 j.2.2
  let u : (S × S) ⊕ (↥B) → (ι → ℂ) → ℂ := Sum.elim d fun β => blockExponent wt β
  have hu : ∀ j, AnalyticOnNhd ℂ (u j) Set.univ := by
    rintro (j | β)
    · exact hd j
    intro s _
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).mul analyticAt_const
  have hv : ∀ j, ∃ s, u j s ≠ 0 := by
    rintro (j | β)
    · exact hn j
    obtain ⟨i, hi⟩ := hw β β.2
    refine ⟨fun k => if k = i then 1 else 0, ?_⟩
    change blockExponent wt β _ ≠ 0
    simp [blockExponent, ite_mul, hi]
  apply (dense_tests u hu hv).mono
  intro a ha
  let γ (z : ℂ) (i : ι) := (a i : ℂ) * z
  have hg : AnalyticOnNhd ℂ γ Set.univ := fun _ _ =>
    analyticAt_pi_iff.mpr fun _ => analyticAt_const.mul analyticAt_id
  refine ⟨⟨hg, hf, hi, ?_⟩, fun β hb => ha (.inr ⟨β, hb⟩)⟩
  intro P hp Q hq
  let j : S × S := (⟨P, hp⟩, ⟨Q, hq⟩)
  refine ⟨d j, hd j, ?_, he j⟩
  apply punctured ((hd j).comp hg (Set.mapsTo_univ _ _)) (t := 1)
  have h₁ : γ 1 = fun i => (a i : ℂ) := funext fun _ => mul_one _
  rw [Function.comp_apply, h₁]
  exact ha (.inl j)

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
