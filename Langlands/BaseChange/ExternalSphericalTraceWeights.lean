import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Representation.Hecke.CornerAction

/-! # Spherical Hecke weights for a product of local factors -/

noncomputable section

open MeasureTheory
open scoped BigOperators TensorProduct

namespace Langlands.Hecke

open HarmonicAnalysis

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup W] [Module ℂ W]

/-- If a corner test acts by a scalar on the fixed vectors, its integrated
operator is that scalar times the normalized projection on the full carrier. -/
theorem integratedAction_corner_eq_smul_unit (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G W) (hρ : IsSmooth ρ) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (f : HeckeAlgebra.Corner μ K hK) (c : ℂ)
    (hc : ∀ v, cornerAction μ ρ hρ K hK f v = c • v) :
    integratedAction μ ρ hρ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f) =
      c • integratedAction μ ρ hρ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1) := by
  let op (h : HeckeAlgebra.Corner μ K hK) :=
    heckeAction μ ρ hρ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h)
  have hmul : op f = (op f).comp (op 1) := by
    change op f = op f * op 1
    unfold op
    rw [← map_mul, ← map_mul, mul_one]
  change op f = c • op 1
  apply LinearMap.ext
  intro v
  let v₀ := fixedProjection μ ρ hρ K hK v
  have hv : (v₀ : W) = op 1 v := by
    rw [fixedProjection_apply, show op 1 =
      heckeAction μ ρ hρ (HeckeAlgebra.normalizedIndicator μ K hK) by
        simp only [op, HeckeAlgebra.Corner.toHeckeAlgebra_one]]
  have hscalar := congrArg (fun a : fixedVectors ρ K.toSubgroup => (a : W)) (hc v₀)
  change op f v₀ = c • (v₀ : W) at hscalar
  calc
    op f v = op f (op 1 v) := LinearMap.congr_fun hmul v
    _ = c • op 1 v := by rw [← hv, hscalar]
    _ = (c • op 1) v := rfl

end Langlands.Hecke

namespace Langlands.BaseChange

open HarmonicAnalysis

universe uI uG uV

/-- In the twisted trace of a finite external tensor, varying the spherical
corner tests multiplies the unit-test value by the product of the individual
Hecke scalars. The twisting endomorphism may couple the tensor factors. -/
def ExternalSphericalTraceWeightsStatement : Prop :=
  ∀ (I : Type uI) [Fintype I] [DecidableEq I] (G : I → Type uG)
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, T2Space (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
    [∀ i, SecondCountableTopology (G i)]
    (V : I → Type uV) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (K : ∀ i, OpenSubgroup (G i)) (hK : ∀ i, IsCompact (K i : Set (G i)))
    (f : ∀ i, Hecke.HeckeAlgebra.Corner (μ i) (K i) (hK i)) (c : I → ℂ),
    (∀ i v, Hecke.cornerAction (μ i) (ρ i) (hρ i).1 (K i) (hK i) (f i) v = c i • v) →
    ∀ A : Module.End ℂ (⨂[ℂ] i, V i),
      let τ := FiniteTensor.external ρ
      let hτ := FiniteTensor.isAdmissible_external ρ hρ
      let test i (h : Hecke.HeckeAlgebra.Corner (μ i) (K i) (hK i)) : SchwartzBruhat (G i) :=
        Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (μ i) (K i) (hK i) h
      twistedDistribution (Measure.pi μ) τ hτ A (SchwartzBruhat.piTensor fun i => test i (f i)) =
        (∏ i, c i) * twistedDistribution (Measure.pi μ) τ hτ A
          (SchwartzBruhat.piTensor fun i => test i 1)

/-- The factor operators are multiples of the projections. Their tensor
product has the product scalar before the twisting endomorphism is inserted. -/
theorem externalSphericalTraceWeights : ExternalSphericalTraceWeightsStatement.{uI, uG, uV} := by
  intro I _ _ G _ _ _ _ _ _ _ _ _ V _ _ μ _ ρ hρ K hK f c hc A τ hτ test
  let upper := SchwartzBruhat.piTensor fun i => test i (f i)
  let unit := SchwartzBruhat.piTensor fun i => test i 1
  have hact : Hecke.integratedAction (Measure.pi μ) τ hτ.1 upper =
      (∏ i, c i) • Hecke.integratedAction (Measure.pi μ) τ hτ.1 unit := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply]
    rw [integratedAction_external_tprod μ ρ (fun i => (hρ i).1) (fun i => test i (f i)),
      integratedAction_external_tprod μ ρ (fun i => (hρ i).1) (fun i => test i 1)]
    have hOp (i : I) :
        Hecke.integratedAction (μ i) (ρ i) (hρ i).1 (test i (f i)) (v i) =
          c i • Hecke.integratedAction (μ i) (ρ i) (hρ i).1 (test i 1) (v i) :=
      LinearMap.congr_fun (Hecke.integratedAction_corner_eq_smul_unit
        (μ i) (ρ i) (hρ i).1 (K i) (hK i) (f i) (c i) (hc i)) (v i)
    exact (congrArg (PiTensorProduct.tprod ℂ) (funext hOp)).trans
      (MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ) c _)
  change twistedDistribution (Measure.pi μ) τ hτ A upper = _ *
    twistedDistribution (Measure.pi μ) τ hτ A unit
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← twistedDistribution_smul,
    twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  change (Hecke.integratedAction (Measure.pi μ) τ hτ.1 upper).comp A =
    (Hecke.integratedAction (Measure.pi μ) τ hτ.1 unit).comp ((∏ i, c i) • A)
  rw [hact, LinearMap.smul_comp, LinearMap.comp_smul]

end Langlands.BaseChange
