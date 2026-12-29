import Langlands.Stabilization.Local.Weighted.Expansions.WeightedProjection

/-! # The height formula with transported actions and weights -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory HarmonicAnalysis BaseChange Spectral WeightedPadic
open scoped Spectral Classical

universe v r

namespace TwistAxes

variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (A : TwistAxes Λ) [TopologicalSpace A.D] {H : Type} [Group H] [TopologicalSpace H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A realization of the induced action for a compact twist, with the maps
identifying the shifted representation and the inserted weight operator. -/
structure Transport (p : H →* A.D) (w : A.U → PontryaginDual A.D)
    (P : InducedAction Λ H V) (B : RealTorus Λ → Module.End ℂ V) (χ : A.Character) where
  Space : Type r
  [add : AddCommGroup Space]
  [module : Module ℂ Space]
  action : InducedAction Λ H Space
  weight : RealTorus Λ → Module.End ℂ Space
  κ : PontryaginDual A.D
  extension : ∀ y, (κ y : ℂ) = (A.extend χ y : ℂ)
  e : A.Q → A.U → V ≃ₗ[ℂ] Space
  intertwines : ∀ q u h v, action.ρ (A.lift q + A.vertical u) h (e q u v) =
    (↑((κ * w u) (p h)) : ℂ) • e q u (P.ρ (A.lift q) h v)
  compatible : ∀ q u v, action.origin (A.lift q + A.vertical u)
      (weight (A.lift q + A.vertical u) (e q u v)) =
    e q u (P.origin (A.lift q) (B (A.lift q) v))

attribute [instance] Transport.add Transport.module

/-- Evaluation of the twisted family, extended by zero to algebraic character indices. -/
def transportTrace [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    {p : H →* A.D} {w : A.U → PontryaginDual A.D} {P : InducedAction Λ H V}
    {B : RealTorus Λ → Module.End ℂ V} (dh : Measure H) [dh.IsHaarMeasure]
    (M : ∀ χ : A.Character, Continuous χ → A.Transport.{v,r} p w P B χ)
    (f : SchwartzBruhat H) (χ : A.Character) (t : RealTorus Λ) : ℂ :=
  if h : Continuous χ then (M χ h).action.weightedCharacter dh (M χ h).weight t f else 0

end TwistAxes

set_option maxHeartbeats 1800000 in
/-- The compact-test coefficient identity III.2.6(1) under operator transport. -/
def InducedProjectionStatement : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (A : TwistAxes Λ) [TopologicalSpace A.D] [IsTopologicalGroup A.D]
    [T2Space A.D] [LocallyCompactSpace A.D] [TotallyDisconnectedSpace A.D]
    [SecondCountableTopology A.D] [MeasurableSpace A.D] [BorelSpace A.D]
    [MeasurableSpace (PontryaginDual A.D)] [BorelSpace (PontryaginDual A.D)]
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [NonarchimedeanGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [TotallyDisconnectedSpace G]
    [TotallyDisconnectedSpace H] [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    {θ : G ≃* G} (T : TwistExtension θ H A.D), T.Untwists → A.d = T.q T.t →
    ∀ {dg : Measure G} {dh : Measure H} {μ : Measure A.D} {ν : Measure (PontryaginDual A.D)}
      [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant] [μ.IsHaarMeasure]
      [ν.IsHaarMeasure], LevelVolume T.i T.q dg dh μ → IsDualHaar μ ν →
    A.volume = μ.real (A.C : Set A.D) →
    ∀ (ho : IsOpen (A.C : Set A.D)), IsCompact (A.C : Set A.D) →
    ∀ (w : A.U → PontryaginDual A.D), Measurable w →
    (let L := (dualLevel (⟨A.C, ho⟩ : OpenSubgroup A.D) : Set (PontryaginDual A.D))
     Set.range w = L ∧ ν.restrict L = ν L • A.du.map w) →
    ∀ (x : Λ), (∀ u, A.fibrePhase u = (w u A.d : ℂ)⁻¹) →
    (∀ u, (w u A.d : ℂ)⁻¹ = phase (-x) (A.vertical u)) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (P : InducedAction Λ H V)
      (hr : ∀ t, IsAdmissible ((P.ρ t).comp T.i)) (B : RealTorus Λ → Module.End ℂ V),
    (∃ Z : OpenSubgroup (Subgroup.center H), ∀ z ∈ Z, ∀ t v, P.ρ t z.val v = v) →
    FullLattice Λ → ∀ (M : ∀ χ : A.Character, Continuous χ → A.Transport.{v,r} T.q w P B χ),
    (∀ χ h f, Continuous (fun t => (M χ h).action.weightedCharacter dh (M χ h).weight t f)) →
    ∀ f : SchwartzBruhat H, ∃ R : SchwartzBruhat G, (∀ g, R g = f (T.j g)) ∧
      let J₀ := fun q => twistedDistribution dg ((P.ρ (A.lift q)).comp T.i) (hr (A.lift q))
        ((P.ρ (A.lift q) T.t).comp ((P.origin (A.lift q)).comp (B (A.lift q)))) R
      let J := A.transportTrace dh M f
      A.Inversion x J₀ J ∧ (Function.support J).Finite ∧
      A.twisted x J₀ = A.average (A.model x J)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InducedProjectionStatement
