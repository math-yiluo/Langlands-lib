import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedStatement

/-! # Temperedness in the twisted compact picture from the exponent criterion -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w

/-- The representation-theoretic input to realization of the induced family. -/
def InducedTemperedStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ)
    (τ : TemperedOmega.{u} N) (R₀ : ∀ ν, sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ ν)
    (I : InducedAction Γ (rationalPoints M.G) (sections Q d τ 0)),
    AdmissibleCharacter M → Induces Q d τ R₀ I → ∀ ν : RealTorus Γ,
    NormalizedExponentAnalyticTemperedStatement.{u} →
    (SmoothRep.of (I.ρ ν) (I.admissible ν).1).HasFiniteLength ∧
    (∃ H : InvariantPositiveForm (I.ρ ν),
      ∀ v w, H.inner (I.origin ν v) (I.origin ν w) = H.inner v w) ∧
    TemperedConstituents M (SmoothRep.of (I.ρ ν) (I.admissible ν).1)

#check InducedTemperedStatement

end Langlands.Stabilization.Local.WeightedPadic
