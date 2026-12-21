import Langlands.Endoscopy.Weighted.ParabolicIncidence
import Langlands.Endoscopy.Weighted.UnitIntegrability

/-! # Two quotient bounds for moving twisted units -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y z w s r

/-- The intermediate weights depend only on the full family up to common
translation on the chambers. -/
def ProjectedInvarianceStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (L : leviSpaces Φ a) (H H' : Finset E → a) (T T' : Finset E → L.val),
      IsPositiveOrthogonalSet Φ a (-H) → IsPositiveOrthogonalSet Φ a (-H') →
      IsPositiveOrthogonalSet Φ L.val (-T) → IsPositiveOrthogonalSet Φ L.val (-T') →
      HeightsUnder Φ Φ L.val a T H → HeightsUnder Φ Φ L.val a T' H' →
      (∃ d, ∀ Q ∈ parabolics Φ a, H' Q = d + H Q) →
      twistedWeight Φ L.val T' = twistedWeight Φ L.val T

/-- Use a parabolic chart at each generic shift for convergence, and a
uniform bound modulo a second subgroup for descent of the modified sum. -/
def MovingUnitTermStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {C : Type t} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    [LocallyCompactSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    {Z L H : Subgroup G} {A : Subgroup M} {J : Subgroup C}
    {dg : Measure G} [dg.IsHaarMeasure] {dm : Measure M} [dm.IsHaarMeasure]
    {dc : Measure C} [dc.IsHaarMeasure] {R : OrbitMeasure dg Z}
    {OL : OrbitMeasure dg L} {j : M ≃ₜ* L} {ML : OrbitMeasure dm A} (_ : OuterMeasures OL j R ML)
    {OH : OrbitMeasure dg H} {q : C ≃ₜ* H} {CH : OrbitMeasure dc J} (W : OuterMeasures OH q R CH)
    {X : Type v} [TopologicalSpace X] [T2Space X] {B : TwistedSpace G X}
    {U : TwistedUnit B} {P : MovingOrbit F I B Z} (D : UnitDeformation.{t,e,v} S P U R)
    {Y : Type s} [TopologicalSpace Y] [T2Space Y] (V : TwistedSpace M Y)
    {A₀ : Type r} [TopologicalSpace A₀] [T2Space A₀] [LocallyCompactSpace A₀]
    (π : Y → A₀) (ι : Y → X) (p : Y) (b : Torus F I → M) (N : Subgroup G) (a : G),
    B.IsTopological → V.IsTopological → Continuous π → (∀ g x, π (V.conj g x) = π x) →
    (∀ g x, ι (V.left g x) = B.left (j g).val (ι x)) →
    (∀ g x, ι (V.right x g) = B.right (ι x) (j g).val) →
    ContractingRadical B ι N a →
    (∀ g : G, ∃ l ∈ L, ∃ n ∈ N, ∃ k ∈ U.K, g = l * n * k) →
    (∀ h, b h ∈ Subgroup.center M) →
    (∀ᶠ h in 𝓝[positions F S] 1, P.p h = ι (V.left (b h) p) ∧
      IsolatedRadical B ι N π (π (V.left (b h) p))) →
    (∀ f : SchwartzBruhat Y, Integrable (fun x : LeftQuotient A =>
      f (V.conj x.out p) * (P.ω (j x.out).val : ℂ)) ML.ν) →
    (∃ d : M → D.a, d 1 = 0 ∧ ∀ l g k, k ∈ U.K → ∀ Q ∈ parabolics D.Φ D.a,
      D.H ((j l).val * g * k) Q = d l + D.H g Q) →
    ∀ T : Set (LeftQuotient H), IsCompact T →
    (∀ᶠ h in 𝓝[positions F S] 1, ∀ g, P.f (B.conj g (P.p h)) ≠ 0 → leftQuotientMap H g ∈ T) →
    (∀ g, leftQuotientMap H g ∈ T →
      ∃ f ∈ Submodule.span ℂ (parabolicTerms.{t,m,e,t,y,t,z} S J CH.ν P.δ),
        ∀ᶠ h in 𝓝[positions F S] 1, outerFiber q (P.integrand h) g = f h) →
    (∀ᶠ h in 𝓝[positions F S] 1, D.IntegrableAt h) ∧ P.Outer.{t,m,e,t,v,t,y,t,z} S W ∧
    ∀ (ι' : Type) (i : leviSpaces D.Φ D.a ≃ ι') (k J' : ι' → Torus F I → ℂ),
      (∀ L', GenericEq S (k (i L')) (D.coefficient L').value ∧ GenericEq S (J' (i L')) (D.value L')) →
      J' ∈ unitTerms.{t,m,e,v,y,z} S k

def MovingUnitStatement : Prop :=
  ProjectedInvarianceStatement.{e} ∧ MovingUnitTermStatement.{t,m,e,v,y,z,w,s,r}

end Langlands.Endoscopy.Weighted.Unramified
