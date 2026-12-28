import Langlands.Endoscopy.GenericIntertwining.ArchimedeanScalarJacquetGluingStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalContinuationReduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWhittakerProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModerateAction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanConvergence

/-! # From scalar Jacquet continuations to entire Whittaker families -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Set Metric Filter
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B P : ParabolicPair R}

namespace ScalarGluing

private theorem cone_anti {r s : ℝ} (hrs : r ≤ s) :
    P.positiveConeTranslate s ⊆ P.positiveConeTranslate r :=
  fun _ hx α hα H hH => hrs.trans_lt (hx α hα H hH)

private theorem cone_cover (x : P.ComplexDual) : ∃ r, x ∈ P.positiveConeTranslate r := by
  suffices h : ∀ᶠ r in atBot, x ∈ P.positiveConeTranslate r from h.exists
  change ∀ᶠ r : ℝ in atBot, ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → r < (x H).re
  refine (eventually_all_finite P.positiveRoots_finite).mpr fun α _ => ?_
  obtain ⟨D, hD⟩ := P.exists_isTraceDual_of_linearForm α
  filter_upwards [eventually_lt_atBot (x D).re] with r hr H hH
  rwa [hH.unique hD]

private theorem cone_connected {p : ℂ → P.ComplexDual} (hp : ParameterLine p) (r : ℝ) :
    IsPreconnected (p ⁻¹' P.positiveConeTranslate r) := by
  obtain ⟨x, d, rfl⟩ := hp
  apply Convex.isPreconnected
  intro z hz w hw a b ha hb hab α hα H hH
  have hz' : r < (x H + z * d H).re := hz α hα H hH
  have hw' : r < (x H + w * d H).re := hw α hα H hH
  change r < (x H + (a • z + b • w) * d H).re
  have he : x H + (a • z + b • w) * d H =
      a • (x H + z * d H) + b • (x H + w * d H) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hab, one_smul]
  rw [he, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hw'
  · calc
      r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz' h)
        (mul_le_mul_of_nonneg_left hw'.le hb)

private theorem cone_unique {f g : P.ComplexDual → ℂ} {r s : ℝ}
    (hf : ∀ p, ParameterLine p → AnalyticOnNhd ℂ (f ∘ p) (p ⁻¹' P.positiveConeTranslate r))
    (hg : ∀ p, ParameterLine p → AnalyticOnNhd ℂ (g ∘ p) (p ⁻¹' P.positiveConeTranslate r))
    (he : EqOn f g (P.positiveConeTranslate s)) :
    EqOn f g (P.positiveConeTranslate r) := by
  intro x hx
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate (max r s)
  let p := fun z : ℂ => x + z • (y - x)
  have hp : ParameterLine p := ⟨_, _, rfl⟩
  have h0 : p 0 = x := by simp [p]
  have h1 : p 1 ∈ P.positiveConeTranslate (max r s) := by simpa [p] using hy
  rw [← h0]
  refine (hf p hp).eqOn_of_preconnected_of_eventuallyEq (hg p hp) (cone_connected hp r)
    (show (1 : ℂ) ∈ p ⁻¹' _ from cone_anti (le_max_left r s) h1) ?_
    (show p 0 ∈ P.positiveConeTranslate r by rwa [h0])
  filter_upwards [((P.isOpen_positiveConeTranslate s).preimage hp.continuous).mem_nhds
    (show (1 : ℂ) ∈ p ⁻¹' _ from cone_anti (le_max_right r s) h1)] with z hz
  exact he hz

private theorem glue {I : P.ComplexDual → ℂ} {t : ℝ}
    (hi : ∀ p, ParameterLine p → AnalyticOnNhd ℂ (I ∘ p) (p ⁻¹' P.positiveConeTranslate t))
    (h : ∀ r : ℝ, ∃ J : P.ComplexDual → ℂ,
      (∀ p, ParameterLine p → AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate r)) ∧
      ∃ s : ℝ, ∀ x ∈ P.positiveConeTranslate s, J x = I x) :
    ∃ L : P.ComplexDual → ℂ, (∀ p, ParameterLine p → AnalyticOnNhd ℂ (L ∘ p) univ) ∧
      EqOn L I (P.positiveConeTranslate t) := by
  choose J hJ s hs using h
  have agrees (r u : ℝ) (x : P.ComplexDual) (hr : x ∈ P.positiveConeTranslate r)
      (hu : x ∈ P.positiveConeTranslate u) : J r x = J u x := by
    apply cone_unique (r := max r u) (s := max (s r) (s u)) (f := J r) (g := J u)
      (fun p hp => (hJ r p hp).mono (preimage_mono (cone_anti (le_max_left r u))))
      (fun p hp => (hJ u p hp).mono (preimage_mono (cone_anti (le_max_right r u))))
    · exact fun y hy => (hs r y (cone_anti (le_max_left _ _) hy)).trans
        (hs u y (cone_anti (le_max_right _ _) hy)).symm
    · exact fun α hα H hH => max_lt (hr α hα H hH) (hu α hα H hH)
  choose a ha using (cone_cover (P := P))
  let L := fun x => J (a x) x
  have eq (r : ℝ) : EqOn L (J r) (P.positiveConeTranslate r) :=
    fun x hx => agrees _ _ x (ha x) hx
  refine ⟨L, ?_, (eq t).trans (cone_unique (hJ t) hi (s := s t) fun x hx => hs t x hx)⟩
  intro p hp z _
  let r := a (p z)
  have hz : z ∈ p ⁻¹' P.positiveConeTranslate r := ha (p z)
  apply (hJ r p hp z hz).congr
  filter_upwards [((P.isOpen_positiveConeTranslate r).preimage hp.continuous).mem_nhds hz]
    with w hw
  exact (eq r hw).symm

private theorem entire_unique {f g : P.ComplexDual → ℂ} {s : ℝ}
    (hf : ∀ p, ParameterLine p → AnalyticOnNhd ℂ (f ∘ p) univ)
    (hg : ∀ p, ParameterLine p → AnalyticOnNhd ℂ (g ∘ p) univ)
    (he : EqOn f g (P.positiveConeTranslate s)) (x : P.ComplexDual) : f x = g x := by
  obtain ⟨r, hr⟩ := cone_cover x
  exact cone_unique (r := r) (fun p hp => (hf p hp).mono (subset_univ _))
    (fun p hp => (hg p hp).mono (subset_univ _)) he hr

private theorem linearize {E : Type*} [AddCommGroup E] [Module ℂ E] {t : ℝ}
    (J : ∀ x ∈ P.positiveConeTranslate t, Module.Dual ℂ E)
    (h : ∀ F : E, ∃ L : P.ComplexDual → ℂ,
      (∀ p, ParameterLine p → AnalyticOnNhd ℂ (L ∘ p) univ) ∧
      ∀ x (hx : x ∈ P.positiveConeTranslate t), L x = J x hx F) :
    ∃ T : P.ComplexDual → Module.Dual ℂ E,
      (∀ F p, ParameterLine p → AnalyticOnNhd ℂ (fun z => T (p z) F) univ) ∧
      ∀ x (hx : x ∈ P.positiveConeTranslate t), T x = J x hx := by
  choose L ha he using h
  let T : P.ComplexDual → Module.Dual ℂ E := fun x =>
    { toFun := fun F => L F x
      map_add' := fun F H => by
        apply entire_unique (g := fun y => L F y + L H y) (s := t) (ha _)
          (fun p hp => (ha F p hp).add (ha H p hp))
        intro y hy
        simp only [he _ y hy, map_add]
      map_smul' := fun a F => by
        rw [RingHom.id_apply, smul_eq_mul]
        apply entire_unique (g := fun y => a * L F y) (s := t) (ha _)
          (fun p hp => analyticOnNhd_const.mul (ha F p hp))
        intro y hy
        simp only [he _ y hy, map_smul, smul_eq_mul] }
  exact ⟨T, ha, fun x hx => LinearMap.ext fun F => he F x hx⟩

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {U : Subgroup G} {χ : U →* ℂˣ}

/-- Propagate continuity along the line first, then the character law using the
holomorphic pairing with the orbit of a flat section on the disk of radius two. -/
private theorem character_at_zero (hu : σ.IsUnitary)
    {p : ℂ → P.ComplexDual} (hp : ParameterLine p)
    (T : ℂ → Module.Dual ℂ (P.normalizedInductionSmooth σ (p 0)))
    (ha : ∀ F, AnalyticOnNhd ℂ (fun z => T z F) univ)
    {A : Set ℂ} (ho : IsOpen A) (h1 : (1 : ℂ) ∈ A)
    (hc : ContinuousForms T A)
    (he : ∀ z ∈ A, ∀ u : U, ∀ F : P.normalizedInductionSmooth σ (p z),
      T z (flatTransport σ (p z) (p 0) (Ind P σ (p z) u F)) =
        (χ u : ℂ) * T z (flatTransport σ (p z) (p 0) F))
    (u : U) (F : P.normalizedInductionSmooth σ (p 0)) :
    T 0 (Ind P σ (p 0) u F) = (χ u : ℂ) * T 0 F := by
  let := P.isUniformAddGroup_smoothInduction σ (p 0)
  let := P.completeSpace_smoothInduction σ (p 0) hu
  let := P.continuousSMul_smoothInduction σ (p 0)
  let := Wall.polynormable_smooth σ (p 0)
  let := Wall.baire_smooth σ (p 0) hu
  have hC := hc.propagate ho ⟨1, h1⟩ (subset_univ _) isOpen_univ isPreconnected_univ ha
  obtain ⟨r, hr, hb⟩ := moving_pairing (T := T) (fun z => hC z (mem_univ _))
    (fun H z => (ha H z (mem_univ _)).differentiableAt)
  let f := fun z => flatTransport σ (p 0) (p z) F
  obtain ⟨_, hm⟩ := hp.moderateFlatAction hu r hr
  obtain ⟨_, _, hf⟩ := hm f (flatTransport_flat p F)
  let g := flatOrbit σ p f (u.val⁻¹)
  have hL := (hb g (hf u.val⁻¹).1).1.analyticOnNhd isOpen_ball
  have hR : AnalyticOnNhd ℂ (fun z => (χ u : ℂ) * T z F) (ball (0 : ℂ) 2) :=
    analyticOnNhd_const.mul ((ha F).mono (subset_univ _))
  have hEq : (fun z => T z (g z)) =ᶠ[𝓝 1] (fun z => (χ u : ℂ) * T z F) := by
    filter_upwards [ho.mem_nhds h1] with z hz
    simpa only [g, flatOrbit, inv_inv, f, flatTransport_trans, flatTransport_self]
      using he z hz u (f z)
  have h0 := hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_ball _ _).isPreconnected
    (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp) hEq
    (show (0 : ℂ) ∈ ball (0 : ℂ) 2 by simp)
  simpa only [g, flatOrbit, inv_inv, f, flatTransport_self] using h0

private theorem character (hu : σ.IsUnitary) {t : ℝ}
    (J : ∀ x ∈ P.positiveConeTranslate t, Whittaker.functionals U χ (Ind P σ x))
    (hc : ∀ x hx, Continuous (J x hx).val)
    (L : ∀ x, Module.Dual ℂ (P.normalizedInductionSmooth σ x))
    (ha : ∀ p : ℂ → P.ComplexDual, ParameterLine p →
      ∀ f : ∀ z, P.normalizedInductionSmooth σ (p z), Flat σ p f →
        AnalyticOnNhd ℂ (fun z => L (p z) (f z)) univ)
    (he : ∀ x hx, L x = (J x hx).val) (x : P.ComplexDual) :
    L x ∈ Whittaker.functionals U χ (Ind P σ x) := by
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate t
  let p := fun z : ℂ => x + z • (y - x)
  have hp : ParameterLine p := ⟨_, _, rfl⟩
  have h1 : p 1 ∈ P.positiveConeTranslate t := by simpa [p] using hy
  suffices L (p 0) ∈ Whittaker.functionals U χ (Ind P σ (p 0)) by
    have h0 : p 0 = x := by simp [p]
    rwa [h0] at this
  let T := fun z => (L (p z)).comp (flatTransport σ (p 0) (p z)).toLinearMap
  have hc' : ContinuousForms T (p ⁻¹' P.positiveConeTranslate t) := by
    intro z hz
    have h : Continuous (L (p z)) := he (p z) hz ▸ hc (p z) hz
    exact h.comp (continuous_flatTransport σ (p 0) (p z) hu)
  have he' (z : ℂ) (hz : p z ∈ P.positiveConeTranslate t) (u : U)
      (F : P.normalizedInductionSmooth σ (p z)) :
      T z (flatTransport σ (p z) (p 0) (Ind P σ (p z) u F)) =
        (χ u : ℂ) * T z (flatTransport σ (p z) (p 0) F) := by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, flatTransport_trans,
      flatTransport_self, he _ hz]
    exact (J (p z) hz).property u F
  intro u F
  have h := character_at_zero hu hp T (fun H => ha p hp _ (flatTransport_flat p H))
    ((P.isOpen_positiveConeTranslate t).preimage hp.continuous) h1 hc' he' u F
  simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, flatTransport_self] using h

end ScalarGluing

open ScalarGluing

/-- Assemble the scalar continuations using a single compact model and
continue the Whittaker identities by pairing with translated flat sections. -/
theorem scalarJacquetGluing : ScalarJacquetGluing.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω hc hu hw hi hs
  obtain ⟨t, ht⟩ := hi
  let J := fun x (hx : x ∈ P.positiveConeTranslate t) =>
    integralFunctional jacquetIntegralWhittaker hc hw x (ht x hx)
  let J₀ := fun x (hx : x ∈ P.positiveConeTranslate t) =>
    (J x hx).val.comp (flatTransport σ 0 x).toLinearMap
  have hj (F : P.normalizedInductionSmooth σ 0) :
      ∃ L : P.ComplexDual → ℂ, (∀ p, ParameterLine p → AnalyticOnNhd ℂ (L ∘ p) univ) ∧
        ∀ x (hx : x ∈ P.positiveConeTranslate t), L x = J₀ x hx F := by
    let I := fun x => ∫ n, integrand c χ ω (flatTransport σ 0 x F) n ∂c.μ
    have hi (p : ℂ → P.ComplexDual) (hp : ParameterLine p) :
        AnalyticOnNhd ℂ (I ∘ p) (p ⁻¹' P.positiveConeTranslate t) := by
      have hf : Flat σ p (fun z => flatTransport σ 0 (p z) F) := by
        intro z k hk
        exact (flatTransport_compact σ _ (p z) F ⟨k, hk⟩).trans
          (flatTransport_compact σ _ (p 0) F ⟨k, hk⟩).symm
      have ho := (P.isOpen_positiveConeTranslate t).preimage hp.continuous
      obtain ⟨x, d, rfl⟩ := hp
      exact hf.analytic_jacquet (c := c) (χ := χ) (ω := ω) ho (fun z hz => ht _ hz _)
    obtain ⟨L, ha, he⟩ := glue hi (hs F)
    exact ⟨L, ha, fun _ hx => he hx⟩
  obtain ⟨T, ha, he⟩ := linearize J₀ hj
  let L := fun x => (T x).comp (flatTransport σ x 0).toLinearMap
  have hL (x : P.ComplexDual) (hx : x ∈ P.positiveConeTranslate t) :
      L x = (J x hx).val := by
    ext F
    simp only [L, he x hx, J₀, LinearMap.comp_apply, LinearEquiv.coe_coe, flatTransport_trans,
      flatTransport_self]
  have han (p : ℂ → P.ComplexDual) (hp : ParameterLine p)
      (f : ∀ z, P.normalizedInductionSmooth σ (p z)) (hf : Flat σ p f) :
      AnalyticOnNhd ℂ (fun z => L (p z) (f z)) univ := by
    have e : (fun z => L (p z) (f z)) =
        fun z => T (p z) (flatTransport σ (p 0) 0 (f 0)) := by
      funext z
      rw [hf.eq_flatTransport 0 z]
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, flatTransport_trans]
    rw [e]
    exact ha _ p hp
  have hcont (x : P.ComplexDual) (hx : x ∈ P.positiveConeTranslate t) :
      Continuous[P.smoothInductionTopology σ x, inferInstance] (J x hx).val :=
    continuous_of_integral hu hw (J x hx) (fun F => ⟨ht x hx F, rfl⟩)
  refine ⟨fun x => ⟨L x, character hu J hcont L han hL x⟩, ⟨⟨t, ?_⟩, han⟩⟩
  intro x hx F
  exact ⟨ht x hx F, congrArg (fun ℓ => ℓ F) (hL x hx).symm⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
