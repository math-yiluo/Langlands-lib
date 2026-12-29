import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction

/-! # The uniform image theorem tested on irreducible inducing data -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- The polynomial functions on the imaginary torus in height coordinates. -/
def phaseSpan {B : Type*} [AddCommGroup B] [Module ℝ B] (Γ : AddSubgroup B) :
    Submodule ℂ (RealTorus Γ → ℂ) :=
  Submodule.span ℂ (Set.range (phase (Λ := Γ)))

/-- Normalized induction with the origin operator of the inducing chart and
no additional phase. -/
def inducingTrace {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F}
    {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (P : InducedAction Γ (rationalPoints M.G) V) (ν : RealTorus Γ) :
    Distribution (rationalPoints M.G) :=
  BaseChange.twistedDistribution M.D.dg (P.ρ ν) (P.admissible ν) (P.origin ν)

/-- Test a property on the entire family induced from each tempered twisted
representation with irreducible underlying representation. -/
def OnInductions {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : SourceSpace F)
    (p : ∀ {B : Type} [AddCommGroup B] [Module ℝ B] (Γ : AddSubgroup B),
      (RealTorus Γ → Distribution (rationalPoints M.G)) → Prop) : Prop :=
  ∀ {N : SourceSpace F} (Q : SourceLevi M N), AdmissibleCharacter N →
    ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (d : Weighted.HeightImage N.α ≃+ Γ), FullLattice Γ →
    ∀ τ : TemperedOmega.{u} N, τ.π.IsIrreducible →
    ∀ R P, SameRestriction Q d τ R → Induces Q d τ R P →
      p Γ (inducingTrace (M := M) P)

/-- The realization direction of the first twisted Paley–Wiener theorem,
with the nonarchimedean uniform level complement. -/
def UniformTraceImageStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ H : CompactOpenSubgroup (rationalPoints M.G),
    ∃ U : CompactOpenSubgroup (rationalPoints M.G),
    ∀ a : Distribution (rationalPoints M.G) →ₗ[ℂ] ℂ,
      (∀ τ : TemperedOmega.{u} M,
        (∀ v : τ.π, (∀ h : H.toSubgroup, τ.π.representation h.val v = v) → v = 0) →
        a τ.trace = 0) →
      OnInductions.{u} M (fun Γ D => (fun ν => a (D ν)) ∈ phaseSpan Γ) →
      ∃ f : SchwartzBruhat (rationalPoints M.G), IsBiInvariant U.toSubgroup f ∧
        ∀ τ : TemperedOmega.{u} M, τ.trace f = a τ.trace

#check UniformTraceImageStatement
#check OnInductions

end Langlands.Stabilization.Local.WeightedPadic
