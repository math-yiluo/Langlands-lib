import Langlands.Stabilization.Local.InductionEntries
import Langlands.Stabilization.Local.TwistedIwasawa
import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction

/-! # The section kernel of twisted induction -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.InductionKernel

open GroupScheme Endoscopy.SimultaneousTransfer Weighted WeightedPadic Spectral
open HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u

/-- Integrated Levi action with imaginary parameter and twisted origin. -/
def entry {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F}
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M) (ν : RealTorus Λ)
    (b : SchwartzBruhat (rationalPoints M.G)) : Module.End ℂ τ.π :=
  let D := heightCoordinates (twistedHeight M.α) e 0
  (Hecke.integratedAction M.D.dg τ.π.representation τ.admissible.1
    (heightMultiply D.linear D.loc D.origin (fun y => phase y ν) b)).comp τ.A.toLinearMap

/-- Kernel columns are genuine sections. Their action on the restricted
section, integrated against the compact character, evaluates the full
twisted operator after applying any algebraic linear functional. -/
def Statement : Prop :=
  InductionEntries.Statement → TwistedIwasawa.Statement →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
    (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)),
    Induces L e τ R P →
    ∀ (ν : RealTorus Λ) (f : SchwartzBruhat (rationalPoints X.G)) B,
    InductionEntries.Values L f B →
    ∃ col : L.L.chart.K → τ.π →ₗ[ℂ] sections L e τ 0,
      (∀ k v x, (R ν (col k v)).val x = entry e τ ν (B x k) v) ∧
      ∀ w x (ℓ : τ.π →ₗ[ℂ] ℂ),
        ℓ ((R ν ((P.integrated X.D.dg ν f).val w)).val x) =
          ∫ k : L.L.chart.K, (X.D.ω k.val : ℂ) *
            ℓ ((R ν (col k ((R ν w).val k.val))).val x) ∂L.L.chart.dk

#check entry
#check Statement

end Langlands.Stabilization.Local.InductionKernel
