import Langlands.Stabilization.Local.WeightedPadic.FaceLaurentProof
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningReduction
import Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof

/-! # Comparing Laurent limits of chamber traces on a translated torus -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic.ShiftedLaurent
open Spectral GMFamily WeightedReal TraceFormula.Ordinary.WeightedCharacter BanachWeight
open FaceLaurent
open private FaceLaurent.inverse_at_base from Langlands.Stabilization.Local.WeightedPadic.FaceLaurentProof

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type*} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {b : Submodule ℝ B} {O : Set (RealTorus Γ)}

/-- Recover continuity from the phases of the projected lattice points. -/
theorem continuous_pull (hΓ : FullLattice Γ) {ρ : Γ →+ Λ} {pull : RealTorus Λ →+ RealTorus Γ}
    (h : DualProjection ρ pull) : Continuous pull := by
  let e := fun (t : RealTorus Γ) (x : Γ) => phase x t
  have he : Continuous e := continuous_pi fun x => phase_continuous x
  have hi : Function.Injective e := fun _ _ eq => realTorus_ext (congrFun eq)
  have : CompactSpace (RealTorus Γ) := hΓ.compact
  apply (he.isClosedEmbedding hi).isInducing.continuous_iff.mpr
  exact continuous_pi fun x => by
    change Continuous (fun s => phase x (pull s))
    rw [show (fun s => phase x (pull s)) = phase (ρ x) from funext (h x)]
    exact phase_continuous _

/-- Continuity on the open set of good denominators determines every existing
limit there. Only dense agreement is needed and no convergence elsewhere. -/
theorem specialize {c : RealTorus Γ → Finset B → StrongDual ℝ b → ℂ}
    (hR : IsRootSet R) (hb : IsLeviSpace R b) (ho : IsOpen O)
    (hf : ∀ T ∈ parabolics R b, Fraction O (fun t => c t T))
    {g : RealTorus Γ → ℂ} (hg : Continuous g) {S : Set (RealTorus Γ)} (hd : Dense S)
    (h : ∀ t ∈ S ∩ O, HasWeight R b (c t) (g t))
    {t : RealTorus Γ} (ht : t ∈ O) {w : ℂ} (hw : HasWeight R b (c t) w) : w = g t := by
  have he : Fraction O (fun t => cM R b (c t)) := by
    refine Fraction.sum (parabolics R b) (fun T t ℓ => c t T ℓ * (theta b T ℓ)⁻¹) ?_
    exact fun T hT => (hf T hT).mul (Fraction.coeff _)
  let l := 𝓝[regular R b] (0 : StrongDual ℝ b)
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR hb 0)
  obtain ⟨n,d,hn,hden,H⟩ := he
  obtain ⟨L,hL⟩ := extend_limit l
  obtain ⟨p,hp⟩ := hn.apply L
  obtain ⟨q,hq⟩ := hden.apply (LinearMap.proj 0)
  let ev (a : Γ →₀ ℂ) (u : RealTorus Γ) := laurent a (fun x => phase x u)
  have e (u) (hu : u ∈ O) (a : ℂ) (ha : HasWeight R b (c u) a) : a * ev q u = ev p u := by
    obtain ⟨hc,_,he⟩ := H u hu
    have ht : Tendsto (n u) l (𝓝 (a * d u 0)) :=
      ((show Tendsto (cM R b (c u)) l (𝓝 a) from ha).mul
        (hc.tendsto.mono_left nhdsWithin_le_nhds)).congr' (he.filter_mono nhdsWithin_le_nhds)
    exact (congrArg (a * ·) (show d u 0 = ev q u from hq u).symm).trans
      ((hL _ _ ht).symm.trans (hp u))
  have eq : Set.EqOn (fun u => g u * ev q u) (ev p) O := by
    apply Set.EqOn.of_subset_closure (s := S ∩ O) ?_
      (hg.mul (TwistPolynomial.continuous_imaginary q)).continuousOn
      (TwistPolynomial.continuous_imaginary p).continuousOn Set.inter_subset_right
    · intro u hu
      exact mem_closure_iff.mpr fun U hU hu' => by
        obtain ⟨x,⟨hx,hx'⟩,hx''⟩ := hd.inter_open_nonempty _ (hU.inter ho) ⟨u,hu',hu⟩
        exact ⟨x,hx,hx'',hx'⟩
    · exact fun u hu => e u hu.2 _ (h u hu)
  have hq' : d t 0 = ev q t := hq t
  exact mul_right_cancel₀ (show ev q t ≠ 0 by rw [← hq']; exact (H t ht).2.1)
    ((e t ht _ hw).trans (eq ht).symm)

section Chamber
variable {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def term (J : Y → H →L[ℂ] K) (A : Y → K →L[ℂ] H) (y : Y) : H →L[ℂ] H :=
  ((A 0).comp (J 0) * Ring.inverse ((A ((2 : ℝ)⁻¹ • y)).comp (J ((2 : ℝ)⁻¹ • y)))) *
    ((J 0).inverse.comp (J y))

variable (J : IntertwinerFraction Γ H K) (A : IntertwinerFraction Γ K H)
  (φ : Y → RealTorus Γ)

def op (t : RealTorus Γ) : Y → H →L[ℂ] H :=
  term (fun y => J.imaginary (t + φ y)) (fun y => A.imaginary (t + φ y))

omit [FiniteDimensional ℂ H] in
theorem unit {T : H →L[ℂ] H} (ht : T.IsInvertible) : IsUnit T := by
  refine ⟨⟨T,T.inverse,?_,?_⟩,rfl⟩
  · exact ContinuousLinearMap.ext ht.self_apply_inverse
  · exact ContinuousLinearMap.ext ht.inverse_apply_self

omit [NormedSpace ℝ Y] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem near (hφ : Continuous φ) (h0 : φ 0 = 0) {t : RealTorus Γ} (ht : t ∈ J.regular) :
    ContinuousAt (fun y => J.imaginary (t + φ y)) 0 := by
  have h : ContinuousAt J.imaginary t :=
    ((TwistPolynomial.continuous_imaginary J.den).continuousAt.inv₀ ht.1).smul
      (TwistPolynomial.continuous_imaginary J.num).continuousAt
  have h' : ContinuousAt (fun y => t + φ y) 0 := continuousAt_const.add hφ.continuousAt
  exact (show ContinuousAt J.imaginary (t + φ 0) by rw [h0,add_zero]; exact h).comp (f := fun y => t + φ y) h'

set_option maxHeartbeats 800000 in
theorem fraction (hφ : Continuous φ) (h0 : φ 0 = 0) (hO : O ⊆ J.regular ∩ A.regular) :
    Operator O (op J A φ) := by
  have h (f : Y → Y) (hc : Continuous f) (hz : f 0 = 0) :
      Operator O (fun t y => J.imaginary (t + φ (f y))) ∧
      Operator O (fun t y => A.imaginary (t + φ (f y))) := by
    have hz' : (φ ∘ f) 0 = 0 := by rw [Function.comp_apply,hz,h0]
    exact ⟨Operator.imaginary J _ (hφ.comp hc).continuousAt hz' (fun _ ht => (hO ht).1),
      Operator.imaginary A _ (hφ.comp hc).continuousAt hz' (fun _ ht => (hO ht).2)⟩
  have hu (t) (ht : t ∈ O) : (J.imaginary (t + φ 0)).IsInvertible ∧
      IsUnit ((A.imaginary (t + φ 0)).comp (J.imaginary (t + φ 0))) := by
    rw [h0,add_zero]
    exact ⟨(hO ht).1.2,unit ((hO ht).2.2.comp (hO ht).1.2)⟩
  obtain ⟨hj,ha⟩ := h (fun _ => 0) continuous_const rfl
  let half := fun y : Y => (2 : ℝ)⁻¹ • y
  have hh : Continuous half := (continuous_const (y := (2 : ℝ)⁻¹)).smul continuous_id
  have hz : half 0 = 0 := smul_zero _
  obtain ⟨hj',ha'⟩ := h half hh hz
  have hinv := (ha'.comp hj').ringInverse (by
    intro t ht
    have hc := (near A φ hφ h0 (hO ht).2).clm_comp (near J φ hφ h0 (hO ht).1)
    exact (show ContinuousAt (fun y => (A.imaginary (t + φ y)).comp (J.imaginary (t + φ y)))
      (half 0) by rw [hz]; exact hc).comp hh.continuousAt) (by
    intro t ht
    rw [hz]
    exact (hu t ht).2)
  exact ((ha.comp hj).comp hinv).comp
    ((FaceLaurent.inverse_at_base hj ha hu).comp (h id continuous_id rfl).1)

end Chamber

open private StageOperators.ratio_apply StageOperators.forward_apply from
  Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof

section Compare
variable {H V K K' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup K'] [NormedSpace ℂ K']
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {J : Y → H →L[ℂ] K} {A : Y → K →L[ℂ] H} {J' : Y → V →L[ℂ] K'} {A' : Y → K' →L[ℂ] V}

theorem compare (i : H ≃ₗ[ℂ] V) (j : K →L[ℂ] K') {c c' : ℂ} (hc : c ≠ 0)
    (hj : (J 0).IsInvertible) (hj' : (J' 0).IsInvertible)
    (hu : ∀ᶠ y in 𝓝 0, IsUnit ((A y).comp (J y)))
    (hu' : ∀ᶠ y in 𝓝 0, IsUnit ((A' y).comp (J' y)))
    (h : ∀ᶠ y in 𝓝 0, (∀ x, j (J y x) = c • J' y (i x)) ∧
      (∀ x, i (A y x) = c' • A' y (j x))) :
    ∀ᶠ y in 𝓝 0, ∀ x, i (term J A y x) = term J' A' y (i x) := by
  have ht : Tendsto (fun y : Y => (2 : ℝ)⁻¹ • y) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero, id_eq] using (tendsto_id (α := Y) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
  have hp : ∀ᶠ y in 𝓝 0, ∀ x, i ((A y).comp (J y) x) =
      (c' * c) • (A' y).comp (J' y) (i x) := by
    filter_upwards [h] with y hy
    intro x
    simp only [ContinuousLinearMap.comp_apply,hy.2,hy.1,map_smul,mul_smul]
  filter_upwards [h, ht.eventually hp, ht.eventually hu, ht.eventually hu'] with y hy hy' h1 h2
  intro x
  have hf := StageOperators.forward_apply i j hc hj hj' h.self_of_nhds.1 hy.1 x
  have hr := StageOperators.ratio_apply i h1 h2 hp.self_of_nhds hy'
  simp only [term, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at hr hf ⊢
  rw [hr, hf]

theorem trace {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ H] [FiniteDimensional ℂ V]
    (i : H ≃ₗ[ℂ] V) {A T : H →L[ℂ] H} {A' T' : V →L[ℂ] V} {z : ℂ}
    (ha : ∀ x, i (A x) = A' (i x)) (ht : ∀ x, i (T x) = z • T' (i x)) :
    weightedBlock A T = z * weightedBlock A' T' := by
  unfold weightedBlock
  rw [← LinearMap.trace_conj' (A.comp T).toLinearMap i, ← smul_eq_mul, ← map_smul]
  congr 1
  ext y
  obtain ⟨x,rfl⟩ := i.surjective y
  change i (A (T (i.symm (i x)))) = z • A' (T' (i x))
  rw [i.symm_apply_apply, ha, ht, map_smul]

end Compare

end Langlands.Stabilization.Local.WeightedPadic.ShiftedLaurent
