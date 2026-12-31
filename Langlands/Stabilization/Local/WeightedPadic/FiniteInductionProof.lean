import Langlands.Stabilization.Local.WeightedPadic.CuspidalSeparationInputs
import Langlands.Stabilization.Local.WeightedPadic.FiniteInductionModelProof
import Langlands.Stabilization.Local.InductionKernelProof
import Langlands.Stabilization.Local.InductionTraceProof
import Langlands.Stabilization.Local.InductionEntriesProof
import Langlands.Stabilization.Local.TwistedIwasawaProof

/-! # Trace of finite-length twisted parabolic induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Hecke.TestFunction BaseChange
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace FiniteKernel
open private InductionKernel.rearrange from Langlands.Stabilization.Local.InductionKernelProof
open private InductionTrace.weights from Langlands.Stabilization.Local.InductionTraceProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  (L : SourceLevi X M) (π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G))
  (hπ : π.IsAdmissible) (A : Module.End ℂ π)
  (τ : SmoothRep.{0,0,u} ℂ (rationalPoints X.G)) (hτ : τ.IsAdmissible)
  (ev : rationalPoints X.G → τ →ₗ[ℂ] π) (B : Module.End ℂ τ)
  (h : SectionModel L π τ ev)
  (hB : ∀ w m x, ev ((rationalTwist X.α).right (L.L.chart.j m) x) (B w) =
    ((X.D.ω x : ℂ) * L.L.chart.root m) • π.representation m (A (ev x w)))
  (f : SchwartzBruhat (rationalPoints X.G))
  (b : rationalPoints X.G → L.L.chart.K → SchwartzBruhat (rationalPoints M.G))
  (hb : InductionEntries.Values L f b)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "I₀" => Hecke.integratedAction M.D.dg π.representation (And.left hπ)
local notation "T₀" => Hecke.integratedAction X.D.dg τ.representation (And.left hτ)

include h in
private theorem ext_ev (v w : τ) (hv : ∀ x, ev x v = ev x w) : v = w := by
  apply sub_eq_zero.mp
  apply h.1
  intro x
  rw [map_sub, hv, sub_self]

include h in
private theorem separate (v w : τ) (hv : ∀ x (ℓ : π →ₗ[ℂ] ℂ), ℓ (ev x v) = ℓ (ev x w)) :
    v = w := by
  apply ext_ev L π τ ev h
  intro x
  apply Module.eval_apply_injective ℂ
  exact LinearMap.ext (hv x)

include h hb in
private theorem columns [CharZero F] :
    ∃ col : L.L.chart.K → π →ₗ[ℂ] τ, ∀ k v x, ev x (col k v) = I₀ (b x k) (A v) := by
  obtain ⟨⟨J, -, hJ, -⟩, hcov, -⟩ := (InductionEntries.inductionEntries L f).2.2 b hb
  have hs (k : L.L.chart.K) (v : π) : ∃ w : τ, ∀ x, ev x w = I₀ (b x k) (A v) := by
    refine h.2.2.2 (fun x => I₀ (b x k) (A v)) ?_ J ?_
    · intro a u x
      let c := (L.L.chart.root a : ℂ) / L.L.chart.root 1
      have he : b (L.L.chart.i a * u.val * x) k = c • leftTranslate a (b x k) := by
        apply Subtype.ext
        funext y
        obtain ⟨m, rfl⟩ : ∃ m, y = a * m := ⟨a⁻¹ * y, (mul_inv_cancel_left a y).symm⟩
        change b (L.L.chart.i a * u.val * x) k (a * m) = c * b x k (a⁻¹ * (a * m))
        rw [inv_mul_cancel_left, hcov]
      dsimp only
      rw [he, map_smul, LinearMap.smul_apply, Hecke.integratedAction_leftTranslate]
    · intro x j hj
      rw [hJ x k j hj]
  choose C hC using hs
  let col (k : L.L.chart.K) : π →ₗ[ℂ] τ :=
    { toFun := C k
      map_add' := by
        intro v w
        apply ext_ev L π τ ev h
        intro x
        rw [hC, map_add, map_add, map_add, hC, hC]
      map_smul' := by
        intro c v
        apply ext_ev L π τ ev h
        intro x
        simp only [RingHom.id_apply, map_smul, hC] }
  exact ⟨col, hC⟩

include h hB in
private theorem at_chart (w : τ) (x : G₀) (ℓ : π →ₗ[ℂ] ℂ)
    (m : M₀) (k : L.L.chart.K) (u : L.L.chart.U) :
    (ℓ.comp (ev x))
      (τ.representation (x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (u.val * k.val)) (B w)) =
      ((X.D.ω k.val : ℂ) * L.L.chart.root m) * ℓ (π.representation m (A (ev k.val w))) := by
  have hu : X.D.ω u.val = 1 := L.measures.radical u.property
  have hr : (L.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive 1).ne'
  have he : ev (u.val * k.val) w = ev k.val w := by
    simpa only [map_one, one_mul, div_self hr, one_smul, Module.End.one_apply] using
      h.2.2.1 w 1 u k.val
  rw [LinearMap.comp_apply, h.2.1, mul_inv_cancel_left, hB, map_mul, hu, one_mul, he,
    map_smul, smul_eq_mul]

include h hB hb in
private theorem evaluate [CharZero F] (w : τ) (x : G₀) (ℓ : π →ₗ[ℂ] ℂ) :
    ℓ (ev x (T₀ f (B w))) = ∫ k : L.L.chart.K, (X.D.ω k.val : ℂ) *
        ℓ (I₀ (b x k) (A (ev k.val w))) ∂L.L.chart.dk := by
  let ψ := ℓ.comp (ev x)
  let H (g : G₀) := f g * ψ (τ.representation g (B w))
  have hc : Continuous H := f.locallyConstant.continuous.mul
    (matrixCoefficient_isLocallyConstant τ.representation ψ (B w) (hτ.1 (B w))).continuous
  have hint : Integrable H X.D.dg := hc.integrable_of_hasCompactSupport (f.hasCompactSupport.mul_right)
  have : SecondCountableTopology L.L.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.L.chart.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  refine (Hecke.integratedAction_dual X.D.dg τ.representation hτ.1 f (B w) ψ).trans ?_
  refine (InductionKernel.rearrange ((TwistedIwasawa.twistedIwasawa X).2.2 L x) hint).trans ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [Hecke.integratedAction_dual, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with m
  rw [hb]
  let d (u : L.L.chart.U) := x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (u.val * k.val)
  change (∫ u, f (d u) * (ℓ.comp (ev x)) (τ.representation (d u) (B w)) ∂L.L.chart.du) = _
  simp only [d, at_chart L π A τ ev B h hB, integral_mul_const]
  ring

private theorem entry_trace {W : Type u} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (g : SchwartzBruhat M₀)
    (p : π →ₗ[ℂ] W) (q : W →ₗ[ℂ] π) (he : (I₀ g).comp A = q.comp p) :
    LinearMap.trace ℂ W (p.comp q) = twistedDistribution M.D.dg π.representation hπ A g := by
  let T := Character.finiteRankIntegratedAction M.D.dg π.representation hπ g
  symm
  exact FiniteRankEnd.trace_eq_of_factorization
    ⟨T.val.comp A, T.property.comp_right _⟩ p q he

include h hB in
private theorem trace [CharZero F] :
    twistedDistribution X.D.dg τ.representation hτ B f =
    twistedDistribution M.D.dg π.representation hπ A
      (L.L.chart.constantTest X.D.ω X.D.continuous f) := by
  obtain ⟨b, hb, -⟩ := (InductionEntries.inductionEntries L f).2.1
  obtain ⟨⟨J, -, hx, hy⟩, -, hd⟩ := (InductionEntries.inductionEntries L f).2.2 b hb
  obtain ⟨col, hc⟩ := columns L π hπ A τ ev h f b hb
  let S := Character.finiteRankIntegratedAction X.D.dg τ.representation hτ f
  let T : finiteRankEnd τ := ⟨S.val.comp B, S.property.comp_right _⟩
  have ha (w : τ) (x : G₀) (ℓ : π →ₗ[ℂ] ℂ) : ℓ (ev x (T.val w)) =
      ∫ k : L.L.chart.K, (X.D.ω k.val : ℂ) * ℓ (I₀ (b x k) (A (ev k.val w))) ∂L.L.chart.dk :=
    evaluate L π hπ A τ hτ ev B h hB f b hb w x ℓ
  let W := fixedVectors τ.representation J.toSubgroup
  have : FiniteDimensional ℂ W := hτ.2 J
  have hcol (k : L.L.chart.K) (v : π) : col k v ∈ W := by
    apply FiniteImageSplitting.mem_fixedVectors_iff.mpr
    intro t ht
    apply ext_ev L π τ ev h
    intro x
    rw [h.2.1, hc, hc, hx x k t ht]
  have hT : T.val.range ≤ W := by
    rintro _ ⟨w, rfl⟩
    apply FiniteImageSplitting.mem_fixedVectors_iff.mpr
    intro t ht
    apply separate L π τ ev h
    intro x ℓ
    rw [h.2.1, ha, ha]
    apply integral_congr_ae
    filter_upwards with k
    rw [hx x k t ht]
  let U := OpenSubgroup.comap L.L.chart.K.subtype continuous_subtype_val J
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  obtain ⟨I, hI, r, c, hs⟩ := InductionTrace.weights L.L.chart.dk (fun k => (X.D.ω k.val : ℂ))
    (X.D.continuous.comp continuous_subtype_val) U
  let p (k : L.L.chart.K) := (col k).codRestrict W (hcol k)
  let q (k : L.L.chart.K) := (ev k.val).comp W.subtype
  have hop : FiniteRankEnd.onSubspace T.val W hT = ∑ i, c i • (p (r i)).comp (q (r i)) := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    apply separate L π τ ev h
    intro x ℓ
    let ψ := (ℓ.comp (ev x)).comp W.subtype
    change ℓ (ev x (T.val w.val)) = ψ ((∑ i, c i • (p (r i)).comp (q (r i))) w)
    rw [ha]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    simp only [ψ, p, q, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.codRestrict_apply, hc]
    apply hs (fun k => ℓ (I₀ (b x k) (A (ev k.val w.val))))
    intro k t ht
    have hh : τ.representation t.val w.val = w.val :=
      FiniteImageSplitting.mem_fixedVectors_iff.mp w.property t.val ht
    have hw : ev (k * t).val w.val = ev k.val w.val := by
      exact (h.2.1 t.val w.val k.val).symm.trans (by rw [hh])
    rw [hw, hy x k t ht]
  have hdiag : L.L.chart.constantTest X.D.ω X.D.continuous f = ∑ i, c i • b (r i).val (r i) := by
    apply Subtype.ext
    funext m
    rw [ParabolicChart.constantTest_apply, hd, Submodule.coe_sum, Finset.sum_apply]
    apply hs (fun k => b k.val k m)
    intro k t ht
    change b (k.val * t.val) (k * t) m = _
    rw [hx k.val (k * t) t.val ht, hy k.val k t ht]
  change FiniteRankEnd.trace T = _
  rw [FiniteRankEnd.trace_eq_subspace T W hT, hop, hdiag, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  apply congrArg (c i • ·)
  exact entry_trace π hπ A (W := W) (b (r i).val (r i)) (p (r i)) (q (r i))
    (LinearMap.ext fun v => (hc (r i) v (r i).val).symm)

end FiniteKernel

/-- Transposing the normalized constant term maps finite-length twisted traces
into the corresponding span on the ambient group. -/
theorem finiteInduction : FiniteInduction.{u} := by
  intro F _ _ _ _ _ X _
  apply Submodule.span_le.mpr
  rintro _ ⟨M, L, -, -, t, ht, rfl⟩
  change t.comp (L.L.chart.constantTest X.D.ω X.D.continuous) ∈ finiteTraces.{u} X
  unfold finiteTraces at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨π, hπ, A, hl, hA, rfl⟩ := ht
    obtain ⟨τ, ev, B, hτ, hlen, h, hi, hB⟩ := finiteInductionModel L π hl A hA
    apply Submodule.subset_span
    exact ⟨τ, hτ, B, hlen, hi, LinearMap.ext fun f =>
      (FiniteKernel.trace L π hπ A τ hτ ev B h hB f).symm⟩
  | zero => exact (finiteTraces X).zero_mem
  | add t s _ _ ht hs => exact (finiteTraces X).add_mem ht hs
  | smul c t _ ht => exact (finiteTraces X).smul_mem c ht

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
