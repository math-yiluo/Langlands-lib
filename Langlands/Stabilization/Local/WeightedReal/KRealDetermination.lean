import Langlands.Endoscopy.GeometricTransfer.RealLeviRegularDetection
import Langlands.Stabilization.Local.WeightedReal.KRealEquisingular
import Langlands.Stabilization.Local.WeightedReal.KRealRestriction
import Langlands.Stabilization.Local.WeightedReal.KRealRegular
import Langlands.Stabilization.Local.WeightedReal.RealRegular

/-! # Determination by common regular orbital integrals on a real K-Levi -/

noncomputable section

open Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

variable {K : MW.KSpace} {L : MW.KLeviSpace K} {B : ∀ i, L.Cover i}
  (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace)

/-- The strongly regular Levi indices that remain strongly regular in
the corresponding ambient component. -/
def kCommonRegular : Set (Σ i, Regular (R.toKSpace.θ i)) :=
  {p | p.2 ∈ realAmbientRegular (L.part p.1)}

/-- Local representability as in the two pairs of equations in MW V.1.11.
The same test works over the given rational class and on sufficiently
nearby common regular orbital evaluations. -/
def kEquiLocal (F : Module.Dual ℂ (kEquiGeom R C ⊗[ℂ] DualMes C)) : Prop :=
  ∀ s : kEquiIndex L, ∃ f : KOrbital.I C ⊗[ℂ] Mes C,
    (∀ d, F (kGeomInclude C (kEquiOrbit R) s d) = kLocalPairing C (kEquiOrbit R s) d f) ∧
    ∃ v ∈ kRegularNull C (kEquiOrbit R s),
      ∀ p ∈ kCommonRegular R, ∀ δ : kEquiGeom R C,
        δ.val.toLinearMap = (invariant C).tests.eval p →
        F (δ ⊗ₜ[ℂ] (coord C).toLinearMap) = kRegularValues C f p + v p

/-- The regular span is contained in the equisingular space. Given real
Levi detection, locally represented functionals on the measured space
agree as soon as they agree on that span with dual measure factors. -/
def KRealDeterminationStatement : Prop :=
  ∀ (K : MW.KSpace) (L : MW.KLeviSpace K) (B : ∀ i, L.Cover i)
    (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace),
    (∀ i : L.support, FiniteGeometricOuterOrder (K.θ i.val)) →
    kRegularSpan C (kCommonRegular R) ≤ kEquiGeom R C ∧
    (RealLeviRegularDetectionStatement → (∀ i, FiniteDimensional ℝ (C i).V) →
      kTestKernel C (kCommonRegular R) = ⊥ ∧
      ∀ F G : Module.Dual ℂ (kEquiGeom R C ⊗[ℂ] DualMes C),
        kEquiLocal R C F → kEquiLocal R C G →
        (∀ δ : kEquiGeom R C, δ.val ∈ kRegularSpan C (kCommonRegular R) →
          ∀ m : DualMes C, F (δ ⊗ₜ[ℂ] m) = G (δ ⊗ₜ[ℂ] m)) → F = G)

#check KRealDeterminationStatement

end Langlands.Stabilization.Local.WeightedReal
