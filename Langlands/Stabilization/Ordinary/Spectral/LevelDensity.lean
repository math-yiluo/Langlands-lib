import Langlands.Stabilization.Ordinary.Spectral.KernelPairs
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! Ordinary character densities with a fixed outer kernel. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical InnerProductSpace
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Ordinary.Spectral.LevelKernel

open CentralDatum.Level
open private test_action from Langlands.Stabilization.Ordinary.Spectral.KernelPairs
attribute [local instance] Measures.haar secondCountableDomain

private theorem diagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) [FiniteDimensional ℂ T.range] :
    ∃ v : Fin (Module.finrank ℂ T.range) → H, ∀ S : H →L[ℂ] H,
      operatorTrace (T * S * T.adjoint) = ∑ i, ⟪v i, S (v i)⟫_ℂ := by
  let e := stdOrthonormalBasis ℂ T.range
  refine ⟨fun i => T.adjoint (e i).val, fun S => ?_⟩
  let R := T.rangeRestrict.comp (S.comp T.adjoint)
  have h : T * S * T.adjoint = T.range.subtypeL.comp R := by ext; rfl
  rw [h, (operatorTrace_finite_compression T.range.subtypeL R).2, operatorTrace_eq_sum_diagonal e]
  exact Finset.sum_congr rfl fun i _ => (T.adjoint_inner_left _ _).symm

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    {m : L.Measures} (K : LevelKernel m) (π : L.Unitary.{0})

/-- The trace against a single middle group element. -/
def density (g : L.Domain) : ℂ :=
  let T := π.val.integratedLinear m.dg K.kernel
  operatorTrace (T * UnitaryOrbit.action π.val.model g * T.adjoint)

private theorem act_apply {D : Type} [Group D] [TopologicalSpace D] (r : UnitaryModel.{0,0} D)
    (g : D) (w : r.P.space) : UnitaryOrbit.action r g w = r.act g w := rfl

private theorem integrated_apply_eq {D : Type} [Group D] [TopologicalSpace D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    (dg : Measure D) [IsFiniteMeasureOnCompacts dg] (r : UnitaryClass.{0,0} D)
    (b : C_c(D, ℂ)) (w : r.model.P.space) :
    r.integratedLinear dg b w = r.model.integrated dg b w := rfl

private theorem vectors :
    ∃ (n : ℕ) (v : Fin n → π.val.model.P.space),
      (∀ g, K.density π g = ∑ i, ⟪v i, π.val.model.act g (v i)⟫_ℂ) ∧
      ∀ b, operatorTrace (action m π (K.test b)) =
        ∑ i, ⟪v i, π.val.model.integrated m.dg b (v i)⟫_ℂ := by
  have := K.finite π
  obtain ⟨v,hv⟩ := diagonal (π.val.integratedLinear m.dg K.kernel)
  refine ⟨_,v,fun g => ?_,fun b => ?_⟩
  · unfold density
    simp only [hv, act_apply]
  · refine (congrArg operatorTrace (test_action (fun _ : Unit => K) () b π)).trans ?_
    simp only [hv, integrated_apply_eq]

theorem density_coefficients :
    ∃ (n : ℕ) (v : Fin n → π.val.model.P.space),
      ∀ g, K.density π g = ∑ i, ⟪v i, π.val.model.act g (v i)⟫_ℂ := by
  obtain ⟨n,v,hv,-⟩ := K.vectors π
  exact ⟨n,v,hv⟩

theorem continuous_density : Continuous (K.density π) := by
  obtain ⟨n,v,hv⟩ := K.density_coefficients π
  rw [funext hv]
  exact continuous_finsetSum _ fun i _ => continuous_const.inner
    (continuous_induced_rng.2 (π.val.model.continuous (v i)))

theorem integrable_density (b : C_c(L.Domain, ℂ)) :
    Integrable (fun g => b g * K.density π g) m.dg :=
  (b.continuous.mul (K.continuous_density π)).integrable_of_hasCompactSupport
    b.hasCompactSupport.mul_right

theorem trace_density (ht : Traceable m π) (b : C_c(L.Domain, ℂ)) :
    ordinaryTrace m π ht (K.test b) = ∫ g, b g * K.density π g ∂m.dg := by
  have := m.lc
  obtain ⟨n,v,hv,hb⟩ := K.vectors π
  have hc (i : Fin n) : Continuous (fun g => π.val.model.act g (v i)) :=
    continuous_induced_rng.2 (π.val.model.continuous (v i))
  have hi (i : Fin n) : Integrable (fun g => b g • π.val.model.act g (v i)) m.dg :=
    (b.continuous.smul (hc i)).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right
  have hj (i : Fin n) : Integrable
      (fun g => b g * ⟪v i, π.val.model.act g (v i)⟫_ℂ) m.dg :=
    (b.continuous.mul (continuous_const.inner (hc i))).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_right
  rw [ordinaryTrace_apply, hb]
  simp only [hv, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hj i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [UnitaryModel.integrated_apply, ← integral_inner (hi i)]
  exact integral_congr_ae (ae_of_all _ fun g => inner_smul_right _ _ _)

/-- Decompose the trace along any measured family of fibres. The parameterization
need only push forward the product measure to the chosen level measure. -/
theorem trace_fibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {dy : Measure Y} [SFinite ν] [SFinite dy]
    {p : X × Y → L.Domain} (hp : MeasurePreserving p (ν.prod dy) m.dg)
    (ht : Traceable m π) (b : C_c(L.Domain, ℂ)) :
    ordinaryTrace m π ht (K.test b) =
      ∫ x, ∫ y, b (p (x,y)) * K.density π (p (x,y)) ∂dy ∂ν := by
  let f := fun g => b g * K.density π g
  have hf := K.integrable_density π b
  have hfm : AEStronglyMeasurable f ((ν.prod dy).map p) := by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  rw [K.trace_density π ht b]
  exact (congrArg (fun dg => ∫ g, f g ∂dg) hp.map_eq.symm).trans
    ((integral_map hp.measurable.aemeasurable hfm).trans
      (integral_prod (f ∘ p) (hp.integrable_comp_of_integrable hf)))

end Langlands.Stabilization.Ordinary.Spectral.LevelKernel
