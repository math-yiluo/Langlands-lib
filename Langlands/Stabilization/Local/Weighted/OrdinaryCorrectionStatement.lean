import Langlands.Stabilization.Local.Weighted.InducedDescent
import Langlands.Stabilization.Local.Weighted.TwistedCorrection

/-! # Identification of the ordinary coefficient in the comparison with a system -/

noncomputable section
open Classical
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The ordinary family in II.1.9 can be computed on ambient chambers.
Its induced coefficients reproduce the determinant sum and the entire
perturbation sum of II.1.7(12) at a matching chart point. -/
def OrdinaryCorrectionLaws : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (U : Finset E) (τ : E → E) (b : a → ℝ),
    IsRootSet R → IsLeviSpace R a → (∀ β ∈ U, ∃ s : ℝ, τ β = s • β) →
    (∀ β ∈ U, restrictedRoot a β ≠ 0 → restrictedRoot a β ∈ restrictedRoots a R) →
    let c := centralizerProduct a U τ b
    let f := correctionFamily a (projectedRho a U τ) b
    let V := fun L : Submodule ℝ E => R.filter fun β => restrictedRoot L β = 0
    let wgt := fun K L => familyZeroValue (V L) K (inducedFamily (V L) K a c)
    (∀ L : Submodule ℝ E, L ≤ a → ∀ P ∈ parabolics (V L) a, c P = f P) ∧
    ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
      [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {Y : Λ → SourceSpace F} {m : Λ}
      (D : InductionInterval.{w,v} Y m E), D.D.space ⊤ = a →
      (∀ k, IsLeviSpace R (D.D.space k)) → (∀ L ∈ leviSpaces R a, ∃ k, D.D.space k = L) →
      ∀ (p : rationalPoints (Y ⊤).G) (t : D.Param p) (x : (Y ⊥).tests.Q)
        (J : Submodule ℝ E → ℂ),
      (∀ k, D.rootCoeff p k t = leviCorrection R a (D.D.space k) f) →
      (∀ r, r ≤ m → D.level p ⊥ r x t = J (D.D.space r)) →
      (∀ r, r ≤ m → D.outerCoeff p r t = wgt (D.D.space m) (D.D.space r)) ∧
      D.phi p x t = ∑ L ∈ leviSpaces R a with L ≤ D.D.space m, wgt (D.D.space m) L * J L

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.OrdinaryCorrectionLaws
