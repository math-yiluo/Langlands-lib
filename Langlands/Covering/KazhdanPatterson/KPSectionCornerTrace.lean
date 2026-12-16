import Langlands.Covering.KazhdanPatterson.KPFixedCentreCornerTrace
import Langlands.Covering.KazhdanPatterson.KPTraceLocalInsertion

/-! # A varying local factor in the trace of an integrated operator -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace Langlands.KazhdanPatterson.KPArchRadial
open HarmonicAnalysis Hecke Hecke.HeckeAlgebra _root_.MeasureTheory Filter
open Analysis.OperatorIdeals TraceFormula.RestrictedTensor

variable {G Y : Type*} [Group G] [Group Y] [TopologicalSpace G]

/-- At each global argument, both local translations act on the argument of
the varying test in a finite sum of evaluations. -/
def IsSectionExtension (A : Type*) [Fintype A] (j : G →* Y) (k : SchwartzBruhat G → Y → ℂ) : Prop :=
  ∀ y, ∃ (d : A → ℂ) (v : A → G), ∀ (f : SchwartzBruhat G) (s t : G),
    k f (j s * y * j t) = ∑ i, d i * f (s * v i * t)

variable {A : Type*} [Fintype A] {j : G →* Y} {k : SchwartzBruhat G → Y → ℂ}
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
local notation "b" => (normalizedIndicator μ K hK : SchwartzBruhat G)
local notation "C" => Corner μ K hK
local notation "f" => Character.cornerTestFunction μ K hK

private theorem sum_integral (d : A → ℂ) (a : SchwartzBruhat G) (r : A → G → G)
    (hr : ∀ i, Continuous (r i)) :
    (∫ x, a x * (∑ i, d i * b (r i x)) ∂μ) = ∑ i, d i * ∫ x, a x * b (r i x) ∂μ := by
  have hi (i) : Integrable (fun x => d i * (a x * b (r i x))) μ :=
    ((a.continuous.mul ((b).continuous.comp (hr i))).integrable_of_hasCompactSupport
      a.hasCompactSupport.mul_right).const_mul _
  simp only [Finset.mul_sum, mul_left_comm (a _)]
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem IsSectionExtension.left (h : IsSectionExtension A j k) (a : C) (y : Y) :
    k (f a) y = kpTraceInsert μ j (f a) (k b) y := by
  obtain ⟨d,v,hv⟩ := h y
  have he (x : G) : k b ((j x)⁻¹ * y) = ∑ i, d i * b (x⁻¹ * v i) := by
    simpa only [map_one,map_inv,mul_one] using hv b x⁻¹ 1
  have ha : TestFunction.convolution μ (f a) b = f a :=
    mul_normalizedIndicator_of_rightInvariant μ K hK _ (Corner.rightInvariant μ K hK a)
  unfold kpTraceInsert
  simp only [he]
  rw [sum_integral μ K hK d (f a) (fun i x => x⁻¹ * v i) (fun _ => continuous_inv.mul_const _)]
  have hh (g : G) : (∫ x, f a x * b (x⁻¹ * g) ∂μ) = f a g :=
    congrArg (fun w : SchwartzBruhat G => w g) ha
  simp only [hh]
  simpa only [map_one,one_mul,mul_one] using hv (f a) 1 1

theorem IsSectionExtension.right [μ.IsInvInvariant] (h : IsSectionExtension A j k) (a : C) (y : Y) :
    k (f a) y = ∫ x, f a x * k b (y * (j x)⁻¹) ∂μ := by
  obtain ⟨d,v,hv⟩ := h y
  have he (x : G) : k b (y * (j x)⁻¹) = ∑ i, d i * b (v i * x⁻¹) := by
    simpa only [map_one,map_inv,one_mul] using hv b 1 x⁻¹
  have ha : TestFunction.convolution μ b (f a) = f a :=
    normalizedIndicator_mul_of_leftInvariant μ K hK _ (Corner.leftInvariant μ K hK a)
  have hg (g : G) : (∫ x, f a x * b (g * x⁻¹) ∂μ) = f a g := by
    have hh := congrArg (fun w : SchwartzBruhat G => w g) ha
    rw [TestFunction.convolution_apply,← integral_mul_left_eq_self _ g,
      ← integral_inv_eq_self _ μ] at hh
    simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,mul_comm (b _)] using hh
  simp only [he]
  rw [sum_integral μ K hK d (f a) (fun i x => v i * x⁻¹) (fun _ => continuous_inv.const_mul _)]
  simp only [hg]
  simpa only [map_one,one_mul,mul_one] using hv (f a) 1 1

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
  (dg : Measure Y) [dg.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Y →* (H →L[ℂ] H)) (hn : ∀ g w, ‖R g w‖ = ‖w‖) (hc : ∀ w, Continuous fun g => R g w)
  (hj : Continuous j)
local notation "P" => kpCornerOperator μ K hK R j hn (fun w => (hc w).comp hj)

include hc hj in
omit [T2Space G] [T2Space Y] in
private theorem right_action [dg.IsMulRightInvariant] (u : Y → ℂ)
    (hu : Continuous u) (hs : HasCompactSupport u) (a : SchwartzBruhat G) (w : H) :
    (∫ g, (∫ x, a x * u (g * (j x)⁻¹) ∂μ) • R g w ∂dg) =
      ∫ x, a x • (∫ g, u g • R g (R (j x) w) ∂dg) ∂μ := by
  let F (x : G) (g : Y) := (a x * u (g * (j x)⁻¹)) • R g w
  have hF : Continuous (Function.uncurry F) :=
    ((a.continuous.comp continuous_fst).mul
      (hu.comp (continuous_snd.mul (hj.comp continuous_fst).inv))).smul ((hc w).comp continuous_snd)
  have hFs : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.intro (a.hasCompactSupport.isCompact.prod
      (hs.isCompact.mul (a.hasCompactSupport.isCompact.image hj)))
    rintro ⟨x,g⟩ h
    by_contra hne
    have ha : a x ≠ 0 := fun h0 => hne (by change F x g = 0; simp [F,h0])
    have hg : u (g * (j x)⁻¹) ≠ 0 := fun h0 => hne (by change F x g = 0; simp [F,h0])
    exact h ⟨subset_tsupport _ ha,_,subset_tsupport _ hg,j x,⟨x,subset_tsupport _ ha,rfl⟩,
      inv_mul_cancel_right _ _⟩
  refine Eq.trans ?_ ((integral_integral_swap (μ := μ) (ν := dg) («f» := F)
    (hF.integrable_of_hasCompactSupport hFs)).symm.trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun _ => (integral_smul_const _ _).symm)
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  rw [← integral_mul_right_eq_self (F x) (j x),← integral_smul]
  simp only [F,mul_inv_cancel_right,map_mul,mul_apply_eq_comp,smul_smul]

variable [μ.IsInvInvariant] [dg.IsMulRightInvariant] (c : ℂ) (T : H →L[ℂ] H)
  (hT : ∀ w, T w = c • ∫ g, k (normalizedIndicator μ K hK) g • R g w ∂dg)
  (hu : Continuous (k (normalizedIndicator μ K hK))) (hs : HasCompactSupport (k (normalizedIndicator μ K hK)))

include hT hu hs in
omit [μ.IsInvInvariant] [dg.IsMulRightInvariant] in
theorem IsSectionExtension.action (h : IsSectionExtension A j k) (a : C) (w : H) :
    P a (T w) = c • ∫ g, k (f a) g • R g w ∂dg := by
  rw [hT,map_smul,show k (f a) = _ from funext (h.left μ K hK a),
    kpTraceInsert.integral μ dg R w (hc w) hj (f a).continuous (f a).hasCompactSupport hu hs]
  rfl

include hT hu hs in
theorem IsSectionExtension.commute (h : IsSectionExtension A j k) (a : C) :
    T ∘L P a = P a ∘L T := by
  ext w
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.action μ K hK dg R hn hc hj c T hT hu hs]
  have hi : Integrable (fun x => f a x • R (j x) w) μ :=
    ((f a).continuous.smul ((hc w).comp hj)).integrable_of_hasCompactSupport (f a).hasCompactSupport.smul_right
  change T (∫ x, f a x • R (j x) w ∂μ) = _
  rw [← T.integral_comp_comm hi,show k (f a) = _ from funext (h.right μ K hK a),
    right_action μ dg R hc hj _ hu hs (f a) w,← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [map_smul,hT,smul_comm])

include hn hc hj hT hu hs in
/-- On a summand with a separating irreducible local model, the trace is
proportional to the local character, with the same constant throughout the corner. -/
theorem IsSectionExtension.trace [TotallyDisconnectedSpace G] (h : IsSectionExtension A j k)
    (ht : IsTraceClass T) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hsep : OccurrencesSeparate R j ρ) (a : C) (S : H →L[ℂ] H)
    (hS : ∀ w, S w = c • ∫ g, k (f a) g • R g w ∂dg) :
    operatorTrace S = Character.distribution μ ρ ha (f a) *
      kpLevelWeight (fixedVectors ρ K.toSubgroup) T := by
  have he := h.action μ K hK dg R hn hc hj c T hT hu hs
  have h1 : P 1 ∘L T = T := by
    ext w
    exact (he 1 w).trans (hT w).symm
  have heq : S = P a ∘L T := by ext w; exact (hS w).trans (he a w).symm
  rw [heq]
  exact kpCornerOperator_trace μ K hK R j hn _ ha hi hsep T ht h1
    (h.commute μ K hK dg R hn hc hj c T hT hu hs) a

end Langlands.KazhdanPatterson.KPArchRadial
