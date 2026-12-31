import Langlands.Endoscopy.Generic.OrdinaryExponential
import Langlands.Endoscopy.Generic.OrdinaryRowsProof
import Langlands.Endoscopy.Generic.SkewOrbitClosedProof
import Langlands.Endoscopy.Generic.ExponentialAlgebraProof
import Langlands.Endoscopy.Tempered.GermDilationProof

/-! # Ordinary rows from local exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula Tempered MulAction NormedSpace Filter
  BaseChange QuotientIntegration HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe h f x a b r

namespace OrdinaryExponential

variable {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F] {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  [FiniteDimensional F A] {H : Type h} [Group H] [TopologicalSpace H]
  {X : Type x} [TopologicalSpace X] [MulAction H X]

private theorem compare (i : X → A) (ρ : H →* Aˣ) (e : OpenPartialHomeomorph X H)
    (hr : Function.Injective ρ) (hi : Function.Injective i)
    (ha : ∀ j v, i (j • v) = (ρ j).val * i v * ((ρ j)⁻¹).val)
    (he : ∀ v ∈ e.source, (ρ (e v)).val = exp (i v))
    (hb : ∀ v ∈ e.source, i v ∈ Metric.eball 0 (expSeries F A).radius) :
    ConjugacyChart e := by
  intro ξ hx η hy j
  let E : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct (ρ j)⁻¹)
  have hE (z : A) : E z = ((ρ j)⁻¹).val * z * (ρ j).val := by
    change ((ρ j)⁻¹).val * z * (((ρ j)⁻¹)⁻¹).val = _
    rw [inv_inv]
  have hm := map_exp_sub_one E (i ξ)
  rw [map_sub, map_one, sub_left_inj] at hm
  rw [← hr.eq_iff, ← Units.val_inj, map_mul, map_mul, map_inv, Units.val_mul,
    Units.val_mul, he _ hx, he _ hy, ← hE, hm, ← hi.eq_iff, ha, map_inv, inv_inv, ← hE]
  exact ⟨fun h => exponentialConjugacy (F := F) (A := A) ⟨E, _, hb ξ hx, rfl⟩
    ⟨AlgEquiv.refl, _, hb η hy, rfl⟩ h, fun h => congrArg exp h⟩

omit [TopologicalSpace H] in
private theorem separable {ρ : H →* Aˣ} {y : H} {v : A}
    (hy : IsSeparable F (ρ y).val) (hv : v ∈ Metric.eball 0 (expSeries F A).radius)
    (j : H) (h : (ρ (j⁻¹ * y * j)).val = exp v) : IsSeparable F v := by
  apply (exponentialAlgebra v 1 hv one_ne_zero).2.mp
  rw [pow_one, ← h, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  let E : A ≃ₐ[F] A := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct (ρ j)⁻¹)
  have hs : IsSeparable F (E (ρ y).val) := hy.map E.toAlgHom E.injective
  change IsSeparable F (((ρ j)⁻¹).val * (ρ y).val * (((ρ j)⁻¹)⁻¹).val) at hs
  rwa [inv_inv] at hs

end OrdinaryExponential

set_option maxHeartbeats 700000 in
theorem ordinaryExponential : OrdinaryExponentialStatement.{h, f, x, a, b, r} := by
  intro H _ _ _ _ _ _ _ _ ν _ F _ _ _ _ _ _ A _ _ _ _ X _ _ _ _ _ _ _ _ σ i ρ e
    hσ h1 hσi hmul hlocal hr hi hic hi0 hskew ha he hexp
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp hexp
  let W := i ⁻¹' Metric.eball 0 (expSeries F A).radius
  let f := e.restrOpen (U ∩ W) (ho.inter (Metric.isOpen_eball.preimage hic))
  have hf : (0 : X) ∈ f.source := by
    refine ⟨he, h0, ?_⟩
    change i 0 ∈ Metric.eball 0 (expSeries F A).radius
    rw [hi0]
    exact Metric.mem_eball_self (exponentialPositiveRadius F A)
  have hfe (v : X) (hv : v ∈ f.source) : (ρ (f v)).val = exp (i v) := hU hv.2.1
  have hf1 : f 0 = 1 := by
    apply hr
    apply Units.ext
    rw [map_one, hfe _ hf, hi0, exp_zero, Units.val_one]
  have hc := OrdinaryExponential.compare (F := F) i ρ f hr hi ha hfe (fun _ hv => hv.2.2)
  refine ⟨f, hf, hf1 ▸ f.map_source hf, fun _ h => h.1, fun _ _ => rfl, hc, ?_⟩
  intro I T d hT hsep
  have hclosed (γ : I) (k : T.Rep γ) (v : X) (hv : v ∈ f.source)
      (hy : IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ k) (f v)) :
      IsClosed (orbit H v) := by
    obtain ⟨j, _, hj⟩ := hy
    change j⁻¹ * T.rep γ k * j = f v at hj
    have hs := OrdinaryExponential.separable (hsep γ k) (v := i v) hv.2.2 j
      (by rw [hj, hfe _ hv])
    exact skewOrbitClosed σ ρ i hσ h1 hσi hmul hlocal hic hi hskew ha
      (minpoly F (i v)) hs v (minpoly.aeval F _)
  obtain ⟨R, hR, hscale⟩ := ordinaryRows (F := F) ν f d T hc hT hclosed
  refine ⟨R, hR, ?_⟩
  intro rank hrank t M π SO ht hM hSO φ
  filter_upwards [hM φ, GermDilation.small ht d φ (f.open_source.mem_nhds hf)] with n hn hs
  have hb : InChart f (regularDilation d (t n) φ) (M n φ) := by
    refine ⟨hs, ?_, fun v hv => hn.2.2 v hv.1⟩
    intro j hj
    have ht' := hn.2.1 hj
    have h : e.symm j ∈ Function.support (regularDilation d (t n) φ) := by
      rw [Function.mem_support, ← hn.2.2 _ (e.map_target ht'), e.right_inv ht']
      exact hj
    exact (e.right_inv ht') ▸ (show e (e.symm j) ∈ f.target from f.map_source (hs h))
  intro γ
  exact (hSO γ _ hb.2.1).trans (hscale rank hrank _ _ _ hb γ)

end Langlands.Endoscopy.Generic
