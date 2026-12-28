import Langlands.Stabilization.Local.OrbitDetection

/-! # Central translation in the twisted induced character -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.CentreInduction

open GroupScheme Endoscopy.SimultaneousTransfer Weighted WeightedPadic Spectral
open BaseChange HarmonicAnalysis Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u

/-- The character formula at an unshifted test, with the normalized
parabolic integral and the Haar measures of the source Levi. -/
def NormalizedTrace : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M),
    AdmissibleCharacter X → AdmissibleCharacter M → FullLattice Λ →
    ∀ R P, SameRestriction L e τ R → Induces L e τ R P →
    ∀ ν (f : SchwartzBruhat (rationalPoints X.G)) (g : SchwartzBruhat (rationalPoints M.G)),
      (∀ y, g y = L.L.chart.constant X.D.ω f y) →
      twistedDistribution X.D.dg (P.ρ ν) (P.admissible ν) (P.origin ν) f = τ.traceAt e ν g

/-- Move the central operator into the inducing twist. The second conclusion
uses this transport and the ordinary test form of the induction identity. -/
def Statement : Prop :=
  (∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (A : TwistedSplitComponent X.α) (a : rationalPoints A.A.toGrp),
    ∀ R P, SameRestriction L e τ R → Induces L e τ R P →
    ∃ m ∈ Subgroup.center (rationalPoints M.G), L.L.chart.i m = rationalPoints.map A.i a ∧
      ∃ σ : TemperedOmega.{u} M, ∃ R' P', σ.π = τ.π ∧
        SameRestriction L e σ R' ∧ Induces L e σ R' P' ∧
        ∀ ν (f : SchwartzBruhat (rationalPoints X.G)),
          twistedDistribution X.D.dg (P.ρ ν) (P.admissible ν) (P.origin ν)
            (leftTranslate (rationalPoints.map A.i a) f) =
          inducingFactor L e ν m *
            twistedDistribution X.D.dg (P'.ρ ν) (P'.admissible ν) (P'.origin ν) f) ∧
  (NormalizedTrace.{u} → TemperedTraceStatement.{u,0} →
    ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
      (laws : DescentLaws.{0}) (A : TwistedSplitComponent X.α),
      AdmissibleCharacter X →
      ∀ {n : ℕ} {e : HeightImage X.α ≃+ Weighted.heightLattice n}
        (O : TraceOrbits.{u,0} e), OrbitDetection.ProperInduction laws A O)

#check Statement

end Langlands.Stabilization.Local.CentreInduction
