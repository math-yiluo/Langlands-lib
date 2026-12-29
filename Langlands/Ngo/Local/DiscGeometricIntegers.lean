import Langlands.Ngo.Local.CameralArc
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Integral elements at the geometric generic point of the disc -/

set_option autoImplicit false
noncomputable section
universe u

namespace Langlands.Ngo.Local

/-- The ring of integral elements in the separable closure of the Laurent
series field is a henselian valuation ring with inertia-invariant reduction
onto the algebraically closed field of constants. -/
def DiscGeometricIntegersStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    let D := integralClosure (PowerSeries K) (GeometricClosure K)
    IsFractionRing D (GeometricClosure K) ∧ ValuationRing D ∧
    ∃ h : HenselianLocalRing D,
      letI := h
      IsAlgClosed (IsLocalRing.ResidueField D) ∧
      ∃ s : D →+* K, (∀ a, s (algebraMap (PowerSeries K) D a) = PowerSeries.constantCoeff a) ∧
        ∀ (σ : Inertia K) (a b : D), σ a.val = b.val → s a = s b

end Langlands.Ngo.Local
