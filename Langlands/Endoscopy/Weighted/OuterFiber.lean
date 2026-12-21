import Langlands.Endoscopy.Weighted.OuterQuotient
import Langlands.Endoscopy.Weighted.ParabolicFiber

/-! # Outer descent for a moving orbital integral -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e u v d y w z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  {X : Type v} {B : TwistedSpace G X} {H Z : Subgroup G} {A : Subgroup D}
  {dg : Measure G} {dd : Measure D}

/-- Integrands on the inner quotient, before multiplication by the common
external scalar. Both the parabolic and the test may depend on the summand. -/
def parabolicTerms (S : Finset (I → ℤ)) (A : Subgroup D) (ν : Measure (LeftQuotient A))
    (δ : Torus F I → ℂ) : Set (Torus F I → LeftQuotient A → ℂ) :=
  {f | ∃ (Y : Type y) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : TwistedSpace D Y)
      (Q : MovingOrbit F I C A), Q.Parabolic.{t,m,e,d,y,w,z} S ν ∧
      (∀ᶠ b in 𝓝[positions F S] 1, Q.δ b = δ b ∧ Integrable (Q.integrand b) ν) ∧
      f = Q.integrand}

/-- A fixed compact bound and level in the outer quotient, with a finite
expansion along each inner fiber over the bound. -/
def MovingOrbit.Outer (P : MovingOrbit F I B Z) (S : Finset (I → ℤ))
    {O : OrbitMeasure dg H} {j : D ≃ₜ* H} {R : OrbitMeasure dg Z} {L : OrbitMeasure dd A}
    (N : OuterMeasures O j R L) : Prop :=
  ∃ (K : OpenSubgroup G) (T : Set (LeftQuotient H)), IsCompact (K : Set G) ∧ IsCompact T ∧
    (∀ᶠ b in 𝓝[positions F S] 1, StronglyMeasurable (P.integrand b) ∧
      Function.support (P.integrand b) ⊆ leftQuotientProjection N.sub ⁻¹' T ∧
      ∀ (k : K) q, P.integrand b (rightTranslate Z k.val q) = P.integrand b q) ∧
    ∀ g, leftQuotientMap H g ∈ T →
      ∃ f ∈ Submodule.span ℂ (parabolicTerms.{t,m,e,d,y,w,z} S A L.ν P.δ),
        ∀ᶠ b in 𝓝[positions F S] 1, outerFiber j (P.integrand b) g = f b

/-- The finite set of representatives can be held fixed as the parameter
varies. Only finitely many eventual equalities are needed. -/
def OuterFiberStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    {X : Type v} {B : TwistedSpace G X} {H Z : Subgroup G} {A : Subgroup D}
    {dg : Measure G} [dg.IsHaarMeasure] {dd : Measure D} [dd.IsHaarMeasure]
    (P : MovingOrbit F I B Z) {O : OrbitMeasure dg H} {j : D ≃ₜ* H}
    {R : OrbitMeasure dg Z} {L : OrbitMeasure dd A} (N : OuterMeasures O j R L),
    P.Outer.{t,m,e,u,v,d,y,w,z} S N →
    (∀ᶠ b in 𝓝[positions F S] 1, Integrable (P.integrand b) R.ν) ∧
    ∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S), GenericEq S (P.integral R.ν) g

end Langlands.Endoscopy.Weighted.Unramified
