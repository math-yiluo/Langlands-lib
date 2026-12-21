import Langlands.Endoscopy.Weighted.ParabolicIntegral
import Langlands.Endoscopy.Weighted.RadicalFiber

/-! # Parabolic descent to corrected orbital integrals -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e u v w z

/-- A parabolic change of variables in a moving orbit. The compact factor
and test are fixed. The changing Jacobian is absorbed in the external scalar. -/
def MovingOrbit.Parabolic {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] {B : TwistedSpace G X} {H : Subgroup G}
    (P : MovingOrbit F I B H) (S : Finset (I → ℤ)) (ν : Measure (LeftQuotient H)) : Prop :=
  ∃ (M : Type w) (_ : Group M) (_ : TopologicalSpace M) (_ : IsTopologicalGroup M)
    (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : T2Space M) (_ : LocallyCompactSpace M)
    (_ : SecondCountableTopology M) (Y : Type z) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (C : TwistedSpace M Y) (A : Subgroup M) (D : ParabolicMeasures B C A H)
    (Q : MovingOrbit F I C A) (f : SchwartzBruhat X) (c : D.P.K → ℂ),
    ν = D.r.ν ∧ P.f = ⇑f ∧ Continuous (fun g => (P.ω g : ℂ)) ∧ D.P.U ≤ P.ω.ker ∧
    Continuous c ∧ Q.f = D.compactConstant P.ω c f ∧ Q.ω = P.ω.comp D.P.i.toMonoidHom ∧
    Q.Cover.{t,m,e,w,z} S D.l.ν ∧
    ∀ᶠ b in 𝓝[positions F S] 1, P.p b = D.P.j (Q.p b) ∧
      (∃ a : ℝ≥0, D.P.Jacobian (Q.p b) a ∧ P.δ b = Q.δ b * (a : ℂ)) ∧
      ∀ (r : M) (n : D.P.U) (k : D.P.K),
        let x := D.P.i r * (n.val * k.val)
        P.f (B.conj x (P.p b)) ≠ 0 → P.v b x = Q.v b r * c k

/-- For a generically integrable moving orbit with such parabolic data,
the normalized integral is generically a finite combination of corrected terms. -/
def ParabolicFiberStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {B : TwistedSpace G X} {H : Subgroup G} (P : MovingOrbit F I B H)
    (ν : Measure (LeftQuotient H)), P.Parabolic.{t,m,e,u,v,w,z} S ν →
    (∀ᶠ b in 𝓝[positions F S] 1, Integrable (P.integrand b) ν) →
    ∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S), GenericEq S (P.integral ν) g

end Langlands.Endoscopy.Weighted.Unramified
