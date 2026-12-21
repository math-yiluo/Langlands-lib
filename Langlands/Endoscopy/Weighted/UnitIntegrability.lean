import Langlands.Endoscopy.Weighted.UnitDeformation

/-! # Integrability of the intermediate weights at a fixed shift -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t e u v w s

/-- A compact bound modulo the Levi and absolute convergence of the unweighted
Levi orbital integrals suffice for the ambient weighted integral. -/
def LeviFiberIntegrabilityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {H Z : Subgroup G} {A : Subgroup M} {dg : Measure G} [dg.IsHaarMeasure]
    {dm : Measure M} [dm.IsHaarMeasure] {O : OrbitMeasure dg H} {j : M ≃ₜ* H}
    {R : OrbitMeasure dg Z} {L : OrbitMeasure dm A} (_ : OuterMeasures O j R L)
    {X : Type v} (B : TwistedSpace G X) (p : X) (hp : Z ≤ B.centralizer p)
    (ω : G →* ℂˣ) (hω : ∀ z : Z, ω z = 1) (f : X → ℂ) (v : G → ℂ)
    (hv : ∀ z : Z, ∀ g, v (z.val * g) = v g) (K : OpenSubgroup G),
    IsCompact (K : Set G) → (∀ k ∈ K, ω k = 1) → (∀ k ∈ K, ∀ x, f (B.conj k x) = f x) →
    (∀ m : H, ∀ g k, k ∈ K → v (m.val * g * k) = v g) →
    (∃ T : Set (LeftQuotient H), IsCompact T ∧ ∀ g, f (B.conj g p) ≠ 0 → leftQuotientMap H g ∈ T) →
    (∀ g, Integrable (fun q : LeftQuotient A =>
      f (B.conj ((j q.out).val * g) p) * (ω (j q.out).val : ℂ)) L.ν) →
    let φ := twistedIntegrand B p Z hp ω hω f v hv
    StronglyMeasurable φ ∧ Integrable φ R.ν

/-- All the intermediate weights use the unshifted orbital integral on the
Levi. The compact bound in the outer quotient may depend on the shift. -/
def ShiftedUnitIntegrabilityStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {H Z : Subgroup G} {A : Subgroup M} {dg : Measure G} [dg.IsHaarMeasure]
    {dm : Measure M} [dm.IsHaarMeasure] {O : OrbitMeasure dg H} {j : M ≃ₜ* H}
    {R : OrbitMeasure dg Z} {L : OrbitMeasure dm A} (_ : OuterMeasures O j R L)
    {X : Type v} [TopologicalSpace X] [T2Space X] {B : TwistedSpace G X}
    {U : TwistedUnit B} {P : MovingOrbit F I B Z} (D : UnitDeformation.{t,e,v} S P U R)
    {Y : Type s} [TopologicalSpace Y] [T2Space Y] (C : TwistedSpace M Y)
    (ι : Y → X) (y : Y) (z : Torus F I → M), B.IsTopological → C.IsTopological →
    (∀ m x, ι (C.left m x) = B.left (j m).val (ι x)) →
    (∀ m x, ι (C.right x m) = B.right (ι x) (j m).val) →
    (∀ h, z h ∈ Subgroup.center M) →
    (∀ f : SchwartzBruhat Y, Integrable (fun q : LeftQuotient A =>
      f (C.conj q.out y) * (P.ω (j q.out).val : ℂ)) L.ν) →
    (∀ J : GMFamily.leviSpaces D.Φ D.a, ∀ m : H, ∀ g k, k ∈ U.K →
      twistedWeight D.Φ J.val (D.T J (m.val * g * k)) = twistedWeight D.Φ J.val (D.T J g)) →
    (∀ᶠ h in 𝓝[positions F S] 1, P.p h = ι (C.left (z h) y) ∧
      ∃ T : Set (LeftQuotient H), IsCompact T ∧
        ∀ g, U.test B (B.conj g (P.p h)) ≠ 0 → leftQuotientMap H g ∈ T) →
    ∀ᶠ h in 𝓝[positions F S] 1, D.IntegrableAt h

def UnitIntegrabilityStatement : Prop :=
  LeviFiberIntegrabilityStatement.{u,v,w} ∧ ShiftedUnitIntegrabilityStatement.{t,e,v,w,s}

end Langlands.Endoscopy.Weighted.Unramified
