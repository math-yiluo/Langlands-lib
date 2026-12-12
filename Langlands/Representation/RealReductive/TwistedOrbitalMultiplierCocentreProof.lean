import Langlands.Representation.RealReductive.TwistedOrbitalCommutator
import Langlands.Representation.RealReductive.TwistedOrbitalMultiplierCocentreStatement
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Factorization of regularized orbital integrals through the twisted cocentre -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Manifold ContDiff

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem distributionTransport_involutive (R : RealReductiveGroup 𝔸 G)
    (θ : R.SmoothKAutomorphism) (hθ : Function.Involutive θ.toMulEquiv) :
    Function.Involutive θ.distributionTransport := by
  have hInv (x : G) : θ.toMulEquiv.symm x = θ.toMulEquiv x :=
    θ.toMulEquiv.injective ((θ.toMulEquiv.apply_symm_apply x).trans (hθ x).symm)
  intro a
  apply Subtype.ext
  change θ.transport (θ.transport a.val) = a.val
  ext f x
  rw [θ.transport_apply_apply, θ.transport_apply_apply]
  have hf : θ.pullback (θ.pullback f) = f := Subtype.ext (funext fun y => congrArg f.val (hθ y))
  rw [hf, hInv, hInv, hθ]

set_option maxHeartbeats 600000 in
/-- Compatibility with both distribution convolution actions carries every generating
commutator to a mixed commutator with zero twisted orbital integral. -/
theorem twistedOrbitalMultiplierCocentre (R : RealReductiveGroup 𝔸 G) :
    TwistedOrbitalMultiplierCocentreStatement R := by
  intro θ hθ δ hClosed ν hν hRight M hM
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := R.expChartedSpace
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let _ : T2Space G := R.isEmbedding.t2Space
  let _ : SecondCountableTopology G := R.secondCountableTopology
  let _ : MeasurableSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)) := borel _
  let θc : G ≃ₜ* G :=
    { θ.toMulEquiv with
      continuous_toFun := θ.toHomeomorph.continuous
      continuous_invFun := θ.toHomeomorph.symm.continuous }
  have hOrbit : IsClosed (TwistedOrbit θc δ) := by
    change IsClosed (Set.range fun x : G => twistedConj θ.toMulEquiv x δ)
    convert hClosed using 1
    ext x
    simp [mem_twistedClass, twistedConj]
  have hIntegrable (f : R.biKFiniteTestFunctions) :
      Integrable (twistedOrbitFunction θ.toMulEquiv δ (f : G → ℂ)) ν := by
    obtain ⟨hSmooth, hSupport⟩ := R.mem_smoothTestFunctions.mp f.property.1
    let mq : MeasurableSpace (LeftQuotient (twistedCentralizer θc δ)) := borel _
    have bq : @BorelSpace _ _ mq := ⟨rfl⟩
    exact @twistedOrbitFunction_integrable_of_isClosed G _ _ θc δ _ _ _ _ hOrbit
      mq bq ν hν f hSmooth.continuous hSupport
  let L : R.biKFiniteTestFunctions →+ ℂ :=
    { toFun := fun f => twistedOrbitalIntegral θ.toMulEquiv δ ν (f : G → ℂ)
      map_zero' := by
        unfold twistedOrbitalIntegral
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_) |>.trans
          (integral_zero _ _)
        induction q using Quotient.inductionOn
        rfl
      map_add' := fun f g => by
        unfold twistedOrbitalIntegral
        rw [← integral_add (hIntegrable f) (hIntegrable g)]
        apply integral_congr_ae
        filter_upwards with q
        induction q using Quotient.inductionOn
        rfl }
  let Φ := L.comp M.toAddMonoidHom
  have hTr := distributionTransport_involutive R θ hθ
  have hGenerators (a b : R.kFiniteDistributionAlgebra) :
      Φ (θ.distributionTransport a * b) = Φ (b * a) := by
    apply sub_eq_zero.mp
    rw [← map_sub, show Φ (θ.distributionTransport a * b - b * a) =
      twistedOrbitalIntegral θ.toMulEquiv δ ν
        ((M (θ.distributionTransport a * b) : G → ℂ) - (M (b * a) : G → ℂ)) by
          change L (M (θ.distributionTransport a * b - b * a)) = _
          rw [map_sub]
          rfl, (hM (θ.distributionTransport a) b).1, (hM a b).2]
    simpa only [hTr a] using R.twistedOrbitalCommutatorStatement θ δ hClosed ν hν hRight
      (θ.distributionTransport a) (M b) (M b).property.1
  intro d hd
  change Φ d = 0
  rw [← Langlands.TwistedCocentre.lift_mk θ.distributionTransport Φ hGenerators,
    (Langlands.TwistedCocentre.mk_eq_zero_iff θ.distributionTransport).mpr hd, map_zero]

end Langlands.RealReductive
