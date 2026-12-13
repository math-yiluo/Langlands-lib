import Langlands.Representation.RealReductive.CompactCartanTestReductionStatement
import Langlands.Representation.RealReductive.CompactOrbitalSmooth
import Langlands.Representation.RealReductive.EllipticRhoDenominatorSmooth
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.RhoCoverOneSidedLimits

/-! # Smooth extension through compact Cartan walls for compact tests -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open RealReductiveGroup
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- The invariant integral itself is a smooth representative on the
noncompact-imaginary regular locus for a compactly supported test. -/
theorem compactCartanTestExtension : CompactCartanTestExtensionStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν f hs
  refine ⟨R.invariantIntegral h P ν f.val, ?_, fun _ _ => rfl⟩
  intro x hx
  have hr : ∀ α ∈ P, R.IsCartanRoot h α := fun _ hα => hP.isCartanRoot hα
  simp only [rhoCoverExtend_rhoCoverCurve_eq_mul_expOfRoots hR hh.1 hr]
  have ho := contDiffAt_cartanOrbitalIntegral_compact hR (connectedRealPointsInnerType A G R hR)
    hh hP hν f.property.1 hs x.val.1 hx
  exact (contDiffAt_sign_mul_weylDenominator hR hh hP x).mul ho

end Langlands.RealReductive
