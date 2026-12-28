import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketAction
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Unitary.IntegratedOperator

/-! # Integrating on all tests via finite-dimensional range estimates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w a p

private theorem integral_linear {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {V : Type w} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (m : Measure G)
    (π : G →* (V →L[ℂ] V)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => π g x) (Q : Submodule ℂ (G → ℂ))
    (hi : ∀ f : Q, Integrable f.val m) :
    ∃ B : Q →ₗ[ℂ] (V →L[ℂ] V), (∀ f, Integrates m π f.val (B f)) ∧
      ∀ f, ‖B f‖ ≤ ∫ g, ‖f.val g‖ ∂m := by
  have hm : ∀ x, AEStronglyMeasurable (fun g => π g x) m := fun x => (hc x).aestronglyMeasurable
  have hi' (f : Q) := isometricActionIntegrand_integrable m π hn hm f.val (hi f)
  let B : Q →ₗ[ℂ] (V →L[ℂ] V) := {
    toFun f := integratedIsometricAction m π hn hm f.val (hi f)
    map_add' f g := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [integratedIsometricAction_apply, Submodule.coe_add, Pi.add_apply, add_smul,
        add_apply, integral_add (hi' f x) (hi' g x)]
    map_smul' z f := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [RingHom.id_apply, integratedIsometricAction_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul, smul_apply] }
  exact ⟨B, fun f y => ⟨hi' f y, rfl⟩,
    fun f => integratedIsometricAction_norm_le m π hn hm f.val (hi f)⟩

private theorem trace_of_bound {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (K : Submodule ℂ V) [FiniteDimensional ℂ K] (D : V →L[ℂ] V)
    (h : ∀ y, D y ∈ K) : IsTraceClass D := by
  have e : D = K.subtypeL.comp (D.codRestrict K h) := by ext; rfl
  exact e.symm ▸ (operatorTrace_finite_compression K.subtypeL (D.codRestrict K h)).1

theorem packetAction : PacketActionStatement.{w,a,p} := by
  intro pure range F _ _ X _ _ H σ U S N P R ρ hπ hu J A _ _ test W T M hC hd hs hm hl
  let Q := X.D.symmetric σ
  obtain ⟨B, hint, hnorm⟩ := integral_linear Measure.haar R.ρ R.isometric
    (fun _ => R.continuous.comp (continuous_id.prodMk continuous_const)) Q
    (fun f => H.test ⟨f.val, f.property.1⟩)
  have bound (j : J) : ∃ D : A j →L[ℂ] (R.V →L[ℂ] R.V),
      (∀ b, D b = B (test j b)) ∧ ∃ K : Submodule ℂ R.V,
        FiniteDimensional ℂ K ∧ ∀ b y, D b y ∈ K := by
    obtain ⟨C, hc⟩ := hC j
    let D := (B.comp (test j)).mkContinuous C (fun b => (hnorm (test j b)).trans (hc b))
    obtain ⟨K, hK, hk⟩ := range R (T j) (M j) (hm j)
    refine ⟨D, fun _ => rfl, K, hK, fun b => hk D (W j) ?_ b (hd j b)⟩
    intro a ha
    obtain ⟨u, L, hf, hi, hr, hp⟩ := hl j a ha
    exact ⟨L, pure N P R ρ hπ hu (T j) (test j a).val u hf _ L (hint _) hi, hr, hp⟩
  suffices ht : ∀ f, IsTraceClass (B f) from ⟨⟨B, hint, ht⟩, bound⟩
  intro f
  have hf : f ∈ Submodule.span ℂ {f | ∃ j b, test j b = f} := by rw [hs]; exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, b, rfl⟩ := h
    obtain ⟨D, hD, K, hK, hk⟩ := bound j
    rw [← hD b]
    exact trace_of_bound K _ (hk b)
  | zero => rw [map_zero]; exact isTraceClass_zero
  | add _ _ _ _ h k => rw [map_add]; exact isTraceClass_add _ _ h k
  | smul z _ _ h => rw [map_smul]; exact isTraceClass_smul z _ h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
