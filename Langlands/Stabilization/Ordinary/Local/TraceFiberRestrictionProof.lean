import Langlands.Stabilization.Ordinary.Local.TraceFiberRestriction
import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameterProof
import Langlands.Global.CompletionPadic
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.Stabilization.Geometric.KGroupCentre

/-! # The kernel on the full trace fibers -/

open Filter Topology MeasureTheory Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology
attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

private theorem compact_trace_cut {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {J : Type s} {C U : Set (J → AtPlace F (Sum.inr v))}
    (hC : IsCompact C) (hU : U ∈ 𝓝ˢ C) :
    ∃ W ∈ 𝓝ˢ C, W ⊆ U ∧ IsClopen W := by
  have hdim : ZeroDimensionalSpace (AtPlace F (Sum.inr v)) := by
    let : ValuativeRel (FiniteCompletion F v) := (CompletionPadic.topologicalData v).valuativeRel
    have : IsNonarchimedeanLocalField (FiniteCompletion F v) := (CompletionPadic.topologicalData v).localField
    have : TotallyDisconnectedSpace (FiniteCompletion F v) :=
      Langlands.LocalField.nonarchimedeanLocalFieldTotallyDisconnected _
    exact inferInstanceAs (ZeroDimensionalSpace (FiniteCompletion F v))
  have box (c : C) : ∃ W, IsClopen W ∧ c.val ∈ W ∧ W ⊆ U := by
    obtain ⟨W, ⟨V, S, hV, rfl⟩, hc, hw⟩ := (isTopologicalBasis_pi
      (fun _ : J => isTopologicalBasis_isClopen (X := AtPlace F (Sum.inr v)))).mem_nhds_iff.mp
        (mem_nhdsSet_iff_forall.mp hU _ c.property)
    refine ⟨_, ?_, hc, hw⟩
    rw [Set.pi_def]
    exact S.finite_toSet.isClopen_biInter fun i hi => (show IsClopen (V i) from hV i hi).preimage
      (continuous_apply i)
  choose W hcl hx hw using box
  obtain ⟨S, hS⟩ := hC.elim_finite_subcover W (fun i => (hcl i).isOpen)
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  have hc : IsClopen (⋃ i ∈ S, W i) := isClopen_biUnion_finset fun i _ => hcl i
  exact ⟨_, hc.isOpen.mem_nhdsSet.mpr hS, Set.iUnion₂_subset fun i _ => hw i, hc⟩

section Restriction

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} {Y : Type s} [TopologicalSpace Y] [T2Space Y]
  (m : H.Measures) (hc : m.Converges) (π : ∀ i, (H.C i).points → Y)
  (hcont : ∀ i, Continuous (π i)) (hZ : ∀ i z x, π i (H.embed i z * x) = π i x)
  (hconj : ∀ i (x y : (H.C i).points), π i (y⁻¹ * x * y) = π i x)
  {C : Set Y}

include hcont hZ in
private theorem near_zero (f : H.Test) (hf : ∀ i x, π i x ∈ C → (f i).val x = 0) :
    ∀ᶠ c in 𝓝ˢ C, ∀ i x, π i x = c → (f i).val x = 0 := by
  let := H.finite
  apply eventually_all.mpr
  intro i
  obtain ⟨hlc, heq, K, hK, hsup⟩ := (f i).property
  have hclosed : IsClosed {x | (f i).val x ≠ 0} :=
    (IsLocallyConstant.isOpen_fiber hlc 0).isClosed_compl
  let S := π i '' (K ∩ {x | (f i).val x ≠ 0})
  have hS : IsCompact S := (hK.inter_right hclosed).image (hcont i)
  have hu : Sᶜ ∈ 𝓝ˢ C := by
    apply hS.isClosed.isOpen_compl.mem_nhdsSet.mpr
    rintro _ hx ⟨x, ⟨_, hn⟩, rfl⟩
    exact hn (hf i x hx)
  filter_upwards [hu] with c h x hx
  by_contra hn
  obtain ⟨z, hz⟩ := hsup x hn
  exact h ⟨_, ⟨hz, show (f i).val (H.embed i z * x) ≠ 0 by
    rw [heq]; exact mul_ne_zero (Units.ne_zero _) hn⟩, (hZ i z x).trans hx⟩

private theorem conj_test (i : H.I) (f : H.componentTests i) (y : (H.C i).points)
    [IsTopologicalGroup (H.C i).points] :
    (fun x => f.val (y⁻¹ * x * y)) ∈ H.componentTests i := by
  obtain ⟨hlc, heq, K, hK, hsup⟩ := f.property
  have hcomm (z : H.Z) (x) : y⁻¹ * (H.embed i z * x) * y = H.embed i z * (y⁻¹ * x * y) := by
    rw [← mul_assoc, (H.central i z y⁻¹).eq.symm, mul_assoc, mul_assoc, mul_assoc]
  have hc (z w : (H.C i).points) : Continuous fun x : (H.C i).points => z * x * w :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨IsLocallyConstant.comp_continuous hlc (hc y⁻¹ y), fun z x => ?_,
    (fun x => y * x * y⁻¹) '' K, hK.image (hc y y⁻¹), ?_⟩
  · exact (congrArg f.val (hcomm z x)).trans (heq z _)
  · intro x hx
    obtain ⟨z, hz⟩ := hsup _ hx
    refine ⟨z, _, hz, ?_⟩
    rw [← hcomm]
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

private theorem conj_orbital (f b : H.Test) (i : H.I) (a : H.Reg i) (y : (H.C i).points)
    (hb : ∀ x, (b i).val x = (f i).val (y⁻¹ * x * y)) :
    m.normalized hc ⟨i, a⟩ b = m.normalized hc ⟨i, a⟩ f := by
  let := m.topological i
  let := m.countable i
  let : MeasurableSpace (H.C i).points := borel _
  let : BorelSpace (H.C i).points := ⟨rfl⟩
  apply (m.normalized_eq_iff hc _ _ _).mpr
  let r := rightTranslate (H.stabilizer i a) y
  have he : H.restrictOrbit i a b = H.restrictOrbit i a f ∘ r := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change (b i).val (x⁻¹ * a.val * x) = (f i).val ((x * y)⁻¹ * a.val * (x * y))
      rw [hb, mul_inv_rev]
      simp only [mul_assoc]
  change (∫ q, H.restrictOrbit i a b q ∂m.quotient i a) = ∫ q, H.restrictOrbit i a f q ∂m.quotient i a
  rw [he]
  exact ((m.orbit i a).compat.right_invariant y).integral_comp
    r.toMeasurableEquiv.measurableEmbedding (H.restrictOrbit i a f)

include hcont hZ hconj in
private theorem germ_zero (f : H.Test) (hf : ∀ i x, π i x ∈ C → (f i).val x = 0) :
    orbitalTestGerm m hc (fun a => π a.1 a.2.val) C f = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have h := near_zero π hcont hZ f hf
  apply mem_comap.mpr
  refine ⟨_, h, ?_⟩
  rintro ⟨i, a⟩ ha
  change m.normalized hc ⟨i, a⟩ f = 0
  have he : H.restrictOrbit i a f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact ha i _ (hconj i a.val x)
  change (H.weight i a : ℂ) * (∫ q, H.restrictOrbit i a f q ∂m.quotient i a) = 0
  simp [he]

include hcont hZ hconj in
private theorem germ_conj (f b : H.Test) (y : ∀ i, (H.C i).points)
    (hb : ∀ i x, π i x ∈ C → (b i).val x = (f i).val ((y i)⁻¹ * x * y i)) :
    orbitalTestGerm m hc (fun a => π a.1 a.2.val) C b =
      orbitalTestGerm m hc (fun a => π a.1 a.2.val) C f := by
  let t : H.Test := fun i => by
    letI := m.topological i
    exact ⟨_, conj_test i (f i) (y i)⟩
  have he := germ_zero m hc π hcont hZ hconj (C := C) (b - t) (fun i x hx =>
    sub_eq_zero.mpr (hb i x hx))
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  apply congrArg (vanishing (m.tests hc) (regularNear (m.tests hc) (fun a => π a.1 a.2.val) C)).mkQ
  apply (Submodule.Quotient.eq (m.tests hc).kernel).mpr
  refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
  change m.normalized hc a (t - f) = 0
  rw [map_sub, sub_eq_zero]
  exact conj_orbital m hc f t a.1 a.2 (y a.1) fun _ => rfl

omit [T2Space Y] in
include hcont hZ hconj in
private theorem cut_kernel (f : H.Test) (W : Set Y) (hW : IsClopen W) (hC : C ⊆ W)
    (h : ∀ a : H.Index, π a.1 a.2.val ∈ W → m.normalized hc a f = 0) :
    ∃ b ∈ (m.tests hc).kernel, ∀ i x, π i x ∈ C → (b i).val x = (f i).val x := by
  classical
  have htest (i : H.I) : (π i ⁻¹' W).indicator (f i).val ∈ H.componentTests i := by
    obtain ⟨hlc, heq, K, hK, hsup⟩ := (f i).property
    refine ⟨(LocallyConstant.indicator ⟨(f i).val, hlc⟩ (hW.preimage (hcont i))).isLocallyConstant,
      ?_, K, hK, ?_⟩
    · intro z x
      simp only [Set.indicator, Set.mem_preimage, hZ, heq]
      split <;> simp
    · intro x hx
      exact hsup x (fun hz => hx (by simp [Set.indicator, hz]))
  let b : H.Test := fun i => ⟨_, htest i⟩
  refine ⟨b, ?_, fun i x hx => Set.indicator_of_mem (show x ∈ π i ⁻¹' W from hC hx) _⟩
  refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
  obtain ⟨i, a⟩ := a
  have he : H.restrictOrbit i a b = if π i a.val ∈ W then H.restrictOrbit i a f else 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [ite_apply]
      change (π i ⁻¹' W).indicator (f i).val (x⁻¹ * a.val * x) =
        if π i a.val ∈ W then (f i).val (x⁻¹ * a.val * x) else 0
      simp only [Set.indicator, Set.mem_preimage, hconj]
  change (H.weight i a : ℂ) * (∫ q, H.restrictOrbit i a b q ∂m.quotient i a) = 0
  rw [he]
  split
  · next ha => exact h ⟨i, a⟩ ha
  · simp

end Restriction

/-- Exact restriction to the full fibers and invariance on them. -/
theorem traceFiberRestriction : TraceFiberRestrictionStatement.{s} := by
  intro F _ _ v H m hc J n ρ hz π p C hC T
  have : T2Space (AtPlace F (Sum.inr v)) := inferInstanceAs (T2Space (FiniteCompletion F v))
  have hp (i) := orbitalTraceParameter _ (H.C i) J (n i) (ρ i)
  have hcont (i) := (hp i).1
  have hZ (i) (z) := (hp i).2.2.2.2 _ (hz i z)
  have hconj (i) := (hp i).2.2.2.1
  refine ⟨(vanishing (m.tests hc) (regularNear (m.tests hc) p C)).mkQ_surjective.comp
    (m.tests hc).kernel.mkQ_surjective, ?_, germ_conj m hc π hcont hZ hconj⟩
  intro f
  constructor
  · intro hf
    have hv : (m.tests hc).classOf f ∈ vanishing (m.tests hc) (regularNear (m.tests hc) p C) :=
      (Submodule.Quotient.mk_eq_zero _).mp hf
    obtain ⟨U, hU, hu⟩ := mem_comap.mp
      (show {i | m.normalized hc i f = 0} ∈ regularNear (m.tests hc) p C from hv)
    obtain ⟨W, hW, hw, hcl⟩ := compact_trace_cut v hC hU
    exact cut_kernel m hc π hcont hZ hconj f W hcl (subset_of_mem_nhdsSet hW)
      fun a ha => hu (show a ∈ p ⁻¹' U from hw ha)
  · rintro ⟨b, hb, he⟩
    change H.Test at b
    have hzero : T b = 0 := by
      have h : (m.tests hc).classOf b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
      let K := vanishing (m.tests hc) (regularNear (m.tests hc) p C)
      exact (congrArg K.mkQ h).trans (map_zero _)
    have hf : T (b - f) = 0 := germ_zero m hc π hcont hZ hconj (C := C) (b - f)
      (fun i x hx => sub_eq_zero.mpr (he i x hx))
    rwa [map_sub, hzero, zero_sub, neg_eq_zero] at hf

end Langlands.Stabilization.Ordinary.Local
