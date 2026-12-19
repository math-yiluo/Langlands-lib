import Langlands.Endoscopy.TwistedSphericalTrace
import Langlands.Endoscopy.TwistedFixedTraceProof
import Langlands.Representation.Unitary.IntegratedActionLeftTranslationProof

/-! # Spherical normalization and the two traces on a fixed component -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

namespace Langlands.Endoscopy.TwistedDiscrete

universe u v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A unitary preserving a line admits a unique phase correction fixing it pointwise. -/
private theorem phaseOnLine (A : V ≃ₗᵢ[ℂ] V) (x : V) (hx : ‖x‖ = 1)
    (hA : A x ∈ Submodule.span ℂ {x}) :
    ∃! c : Circle, ∀ y ∈ Submodule.span ℂ {x}, (c : ℂ) • A y = y := by
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hA
  have hz1 : ‖z‖ = 1 := by
    have e := congrArg norm hz
    rwa [norm_smul, A.norm_map, hx, mul_one] at e
  let d : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz1⟩
  have hc : (↑d⁻¹ : ℂ) • A x = x := by
    rw [Circle.coe_inv, ← hz]
    exact inv_smul_smul₀ d.coe_ne_zero x
  refine ⟨d⁻¹, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, smul_comm, hc]
  · intro c h
    have hne : A x ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [A.norm_map, hx]
      exact one_ne_zero
    exact Circle.ext (smul_left_injective ℂ hne
      ((h x (Submodule.mem_span_singleton_self x)).trans hc.symm))

/-- Trace through the line containing the image, for any right factor fixing its unit vector. -/
private theorem traceOnLine (x : V) (hx : ‖x‖ = 1) (X : V →L[ℂ] V)
    (hX : ∀ y, X y ∈ Submodule.span ℂ {x}) (L : Module.End ℂ V) (hL : L x = x) :
    let S := Submodule.span ℂ {x}
    LinearMap.trace ℂ S ((X.toLinearMap.codRestrict S hX) ∘ₗ L ∘ₗ S.subtype) =
      inner ℂ x (X x) := by
  intro S
  have hxx : inner ℂ x x = 1 := inner_self_eq_one_of_norm_eq_one hx
  have he : X x = inner ℂ x (X x) • x := by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hX x)
    rw [← hb, inner_smul_right, hxx, mul_one]
  have hop : (X.toLinearMap.codRestrict S hX) ∘ₗ L ∘ₗ S.subtype =
      inner ℂ x (X x) • (LinearMap.id : Module.End ℂ S) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change X (L (y : V)) = inner ℂ x (X x) • (y : V)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.property
    rw [← hb, map_smul, hL, map_smul, smul_comm _ b, ← he]
  have hne : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hrank : Module.finrank ℂ S = 1 := finrank_span_singleton hne
  rw [hop, map_smul, LinearMap.trace_id, hrank, Nat.cast_one, smul_eq_mul, mul_one]

/-- A left invariant weight gives fixed vectors. If supported on the subgroup and of
mass one, it preserves each fixed vector. -/
private theorem subgroupTest [CompleteSpace V] {G : Type u} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (ρ : G →* (V →L[ℂ] V))
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)
    (K : Subgroup G) (f : G → ℂ) (hf : Integrable f μ) (hl : ∀ k ∈ K, ∀ g, f (k * g) = f g) :
    let X := integratedIsometricAction μ ρ hn hm f hf
    (∀ x, ∀ k ∈ K, ρ k (X x) = X x) ∧
    ((∀ᵐ g ∂μ, f g ≠ 0 → g ∈ K) → (∫ g, f g ∂μ) = 1 → ∀ x, (∀ k ∈ K, ρ k x = x) →
      X x = x) := by
  constructor
  · intro x k hk
    rw [(integratedActionLeftTranslation G V μ ρ hn hm f hf x k).2,
      integratedIsometricAction_apply]
    simp only [hl _ (K.inv_mem hk)]
  · intro hs hmass x hx
    rw [integratedIsometricAction_apply]
    calc
      _ = ∫ g, f g • x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs] with g hg
        by_cases h : f g = 0
        · simp only [h, zero_smul]
        · rw [hx g (hg h)]
      _ = x := by rw [integral_smul_const, hmass, one_smul]

/-- Normalize the model twist and evaluate both traces using the fixed line. -/
theorem sphericalFixedTrace : SphericalFixedTraceStatement.{u, v} := by
  intro G _ _ _ H _ _ _ μ _ π hπ hn hm E W _ _ hW M ρ hspan hfin K w₀ hw₀ hline
    θ ω U A hθ hω hU hUE hA
  have hwK := (hline w₀).mpr (Submodule.mem_span_singleton_self w₀)
  have hAw : A w₀ ∈ Submodule.span ℂ {w₀} := by
    apply (hline _).mp
    intro k hk
    obtain ⟨g, rfl⟩ := θ.surjective k
    have hg := (hθ g).mp hk
    rw [hA, hwK g hg, hω g hg, Circle.coe_one, one_smul]
  obtain ⟨c, hc, huniq⟩ := phaseOnLine A w₀ hw₀ hAw
  have hc₀ := hc w₀ (Submodule.mem_span_singleton_self w₀)
  refine ⟨c, ⟨fun w hw => hc w ((hline w).mp hw), ?_⟩,
    fun d hd => huniq d fun w hw => hd.1 w ((hline w).mpr hw)⟩
  let S := Submodule.span ℂ {w₀}
  have hnρ : ∀ g w, ‖ρ g w‖ = ‖w‖ := fun g w => hn g w
  have hmρ : ∀ w, AEStronglyMeasurable (fun g => ρ g w) μ := by
    intro w
    apply (W.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable (hm w)).congr
    exact Filter.Eventually.of_forall fun g =>
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (ρ g w)
  -- Use the zero test to obtain one unscaled multiplicity endomorphism.
  have hz : Integrable (fun _ : G => (0 : ℂ)) μ := integrable_zero _ _ _
  have hzero : ∀ w, (W.orthogonalProjectionOnto ∘L
      integratedIsometricAction μ π hn hm _ hz ∘L W.subtypeL) w ∈ S := by
    intro w
    simp
  obtain ⟨_, B, hB, _, hscale⟩ :=
    (fixedTrace μ π hπ hn hm _ hz E W hW hspan S hzero).1 θ ω U A hU hUE hA
  have hBc := (hscale c c.coe_ne_zero).1
  refine ⟨(c : ℂ)⁻¹ • B, hBc, ?_, ?_⟩
  · intro T
    simpa only [hc₀] using hBc T w₀
  intro f hf hl X XW a D D₁
  have hcomp : XW = integratedIsometricAction μ ρ hnρ hmρ f hf :=
    compression_integratedIsometricAction π W hW.2.2.1 μ hn hm hnρ hmρ f hf
  have htest := subgroupTest μ ρ hnρ hmρ K f hf hl
  rw [← hcomp] at htest
  have him : ∀ w, XW w ∈ S := fun w => (hline _).mp (htest.1 w)
  obtain ⟨htw, htc₁, hordinary⟩ := fixedTrace μ π hπ hn hm f hf E W hW hspan S him
  obtain ⟨htc, B', hB', _, hscale'⟩ := htw θ ω U A hU hUE hA
  have hBB : B' = B := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    exact ContinuousLinearMap.ext fun w => (hB' T w).trans (hB T w).symm
  subst B'
  have htr : operatorTrace D = a * LinearMap.trace ℂ M ((c : ℂ)⁻¹ • B) :=
    (hscale' c c.coe_ne_zero).2.trans (congrArg (· * LinearMap.trace ℂ M ((c : ℂ)⁻¹ • B))
      (traceOnLine w₀ hw₀ XW him ((c : ℂ) • A.toLinearEquiv.toLinearMap) hc₀))
  have htr₁ : operatorTrace D₁ = a * (Module.finrank ℂ M : ℂ) :=
    hordinary.trans (congrArg (· * (Module.finrank ℂ M : ℂ))
      (traceOnLine w₀ hw₀ XW him LinearMap.id rfl))
  refine ⟨him, htc, htr, htc₁, htr₁, ?_⟩
  intro hs hmass
  have ha : a = 1 := by
    dsimp only [a]
    rw [htest.2 hs hmass w₀ hwK]
    exact inner_self_eq_one_of_norm_eq_one hw₀
  exact ⟨ha, htr.trans (by rw [ha, one_mul]), htr₁.trans (by rw [ha, one_mul])⟩

end Langlands.Endoscopy.TwistedDiscrete
