import Langlands.Endoscopy.Generic.SignedNormRows
import Langlands.Endoscopy.Generic.SignedTransferRowsProof
import Langlands.Endoscopy.Generic.ExponentialAlgebraProof
import Langlands.Endoscopy.Generic.TwistedIsolationProof
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.Analysis.UltrametricMatrixPower
import Mathlib.RingTheory.Polynomial.Tower

/-! # Separability of Lie representatives from twisted norms -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered QuasiSplitUnitary
  MulAction Filter NormedSpace TraceFormula _root_.Polynomial
open scoped _root_.Topology _root_.Matrix.Norms.Elementwise

universe b r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

namespace SignedNormRows

/-- Descend separability of an element of a finite algebra, possibly noncommutative. -/
theorem restrict {F E A : Type*} [Field F] [CharZero F] [Field E] [Ring A]
    [Algebra F E] [Algebra E A] [Algebra F A] [IsScalarTower F E A]
    [FiniteDimensional F A] {z : A} (hz : IsSeparable E z) : IsSeparable F z := by
  rw [_root_.IsSeparable, PerfectField.separable_iff_squarefree]
  refine IsRadical.squarefree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)) ?_
  intro n p hp
  have h : aeval z (p ^ n) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hp (minpoly.aeval F z)
  have hd : minpoly E z ∣ (p.map (algebraMap F E)) ^ n := by
    apply minpoly.dvd
    rw [← _root_.Polynomial.map_pow, aeval_map_algebraMap, h]
  have he := aeval_eq_zero_of_dvd_aeval_eq_zero
    (hz.squarefree.isRadical n _ hd) (minpoly.aeval E z)
  rw [aeval_map_algebraMap] at he
  exact minpoly.dvd F z he

private theorem norm_square {G : Type*} [Group G] {θ : MulAut G} (hθ : Function.Involutive θ)
    {z y j : G} (hz : θ z = z) (hj : j⁻¹ * y * θ j = z) :
    j⁻¹ * (y * θ y) * j = z ^ 2 := by
  have h := congrArg θ hj
  rw [map_mul, map_mul, map_inv, hθ j, hz] at h
  calc
    _ = (j⁻¹ * y * θ j) * ((θ j)⁻¹ * θ y * j) := by group
    _ = _ := by rw [hj, h, sq]

private theorem lie_separable {F A : Type*} [NontriviallyNormedField F] [CharZero F]
    [ProperSpace F] [IsUltrametricDist F] [NormedRing A] [NormedAlgebra F A]
    [CompleteSpace A] [FiniteDimensional F A]
    {θ : MulAut Aˣ} (hθ : Function.Involutive θ) {y z j : Aˣ} (x : A)
    (hx : x ∈ Metric.eball 0 (expSeries F A).radius) (he : z.val = exp x)
    (hz : θ z = z) (hj : j⁻¹ * y * θ j = z) (hy : IsSeparable F (y * θ y).val) :
    IsSeparable F x := by
  apply (exponentialAlgebra x 2 hx two_ne_zero).2.mp
  rw [← he, sq, ← Units.val_mul, ← sq, ← norm_square hθ hz hj, Units.val_mul, Units.val_mul]
  let L : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct j⁻¹)
  have hs : IsSeparable F (L (y * θ y).val) := hy.map L.toAlgHom L.injective
  change IsSeparable F ((j⁻¹).val * (y * θ y).val * ((j⁻¹)⁻¹).val) at hs
  rwa [inv_inv] at hs

private theorem transport_restr {X H : Type*} [TopologicalSpace X] [TopologicalSpace H] [T2Space H]
    (e : OpenPartialHomeomorph X H) {W : Set X} (hw : IsOpen W) (φ : SchwartzBruhat X)
    (hs : Function.support φ ⊆ (e.restrOpen W hw).source) :
    chartTransport e φ = chartTransport (e.restrOpen W hw) φ := by
  let f := e.restrOpen W hw
  obtain ⟨b, hb⟩ := GermDilation.transport e φ (fun _ h => (hs h).1)
  rw [chartTransport_eq hb, eq_comm]
  apply chartTransport_eq
  refine ⟨hs, ?_, fun v hv => hb.2.2 v hv.1⟩
  intro j hj
  have ht := hb.2.1 hj
  have h : e.symm j ∈ Function.support φ := by
    rw [Function.mem_support, ← hb.2.2 _ (e.map_target ht), e.right_inv ht]
    exact hj
  exact (e.right_inv ht) ▸ (show e (e.symm j) ∈ f.target from f.map_source (hs h))

end SignedNormRows

open SignedNormRows

set_option maxHeartbeats 2400000 in
theorem signedNormRows : SignedNormRowsStatement.{b, r} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ σ hσ n G H ι X i θ
  let _ : IsModuleTopology F X := isModuleTopologyOfFiniteDimensional
  let _ : MeasurableSpace G := _root_.borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := _root_.borel H
  let _ : BorelSpace H := ⟨rfl⟩
  intro m δ _ _ μ _ _ ν _ _ V e P u ha he hloc hf hu
  let L := Matrix (Fin (n + 1)) (Fin (n + 1)) E
  let ringL : NormedRing L :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup L),
      (inferInstance : Ring L) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F L :=
    { (inferInstance : Algebra F L) with norm_smul_le := fun c B => (norm_smul c B).le }
  have : @CompleteSpace L ringL.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin (n + 1) → Fin (n + 1) → E))
  let _ : FiniteDimensional F L := FiniteDimensional.trans F E L
  obtain ⟨W, hw, ho, h0⟩ := mem_nhds_iff.mp hloc
  let B := i ⁻¹' Metric.eball 0 (expSeries F L).radius
  have hB : IsOpen B := Metric.isOpen_eball.preimage (show Continuous i from continuous_subtype_val)
  let f := e.restrOpen (W ∩ B) (ho.inter hB)
  have hf0 : (0 : X) ∈ f.source := by
    refine ⟨he, h0, ?_⟩
    change i 0 ∈ Metric.eball 0 (expSeries F L).radius
    rw [map_zero]
    exact Metric.mem_eball_self (exponentialPositiveRadius F L)
  have hfv : f.target ⊆ V := by
    intro y hy
    rw [← f.right_inv hy]
    exact (hw (f.map_target hy).2.1).1
  have hfe (v : X) (hv : v ∈ f.source) : (ι (f v)).val = exp (i v) := (hw hv.2.1).2
  obtain ⟨U, hU, hU0, hsub, hrow⟩ :=
    signedTransferRows.{b, r} σ hσ n μ ν V f P u ha hf0 hfv hfe hf hu
  refine ⟨U, hU, hU0, fun _ hv => (hsub hv).1, ?_⟩
  intro I T N d rank s t hT hN hsep hr hs ht
  have hp (γ : I) (v : X) (hv : v ∈ U) (hn : N γ (ι (f v))) :
      ∃ p : _root_.Polynomial F, p.Separable ∧ aeval (i v) p = 0 := by
    obtain ⟨k, j, _, hj⟩ := ((hN γ).1 _).mp hn
    have hfix : θ (ι (f v)) = ι (f v) := (mem_groupOf_iff_fixed σ hσ _).mp (f v).property
    have hθ : Function.Involutive θ := glTwist_glTwist σ (n + 1) hσ
    have hy : IsSeparable F (T.rep γ k * θ (T.rep γ k)).val :=
      SignedNormRows.restrict (E := E) (hsep γ k)
    have hx := lie_separable (A := L) (F := F) (j := j) hθ (i v) (hsub hv).2.2
      (hfe _ (hsub hv)) hfix hj hy
    exact ⟨minpoly F (i v), hx, minpoly.aeval F _⟩
  obtain ⟨R, hR, hm⟩ := hrow T N d rank s t hT hN hp hr hs ht
  refine ⟨R, hR, ?_⟩
  intro φ
  filter_upwards [hm φ, GermDilation.small ht d φ (f.open_source.mem_nhds hf0)] with l hl hφ
  unfold tensorLift
  rw [transport_restr e (ho.inter hB) _ hφ]
  exact hl

end Langlands.Endoscopy.Generic
