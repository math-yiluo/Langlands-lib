import Langlands.Endoscopy.Generic.TwistedLattice

/-! # The two finite directions in a split compact chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped Pointwise _root_.Topology
universe g

/-- The two moving axes give a finite product quotient, with pure lifts
and the positive-axis index required in the twisted push formula. -/
def LatticeQuotientStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {X Y T : Type} [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
    [IsUltrametricDist X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [ProperSpace Y]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (θ : MulAut G) (e : OpenPartialHomeomorph ((X × Y) × T) G)
    (A : AddSubgroup X) (B : AddSubgroup Y) (C : AddSubgroup T) (t : ℕ → Fˣ) (d : ℕ),
    ChartAddition F e → (∀ᶠ p in 𝓝 (0 : (X × Y) × T), θ (e p) = e (-p.1,p.2)) →
    IsCompact (A : Set X) → IsOpen (A : Set X) → IsCompact (B : Set Y) → IsOpen (B : Set Y) →
    IsCompact (C : Set T) → IsOpen (C : Set T) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    Module.finrank F Y = Module.finrank F X + d →
    let L := ((A : Set X) ×ˢ (B : Set Y)) ×ˢ (C : Set T)
    let D := fun p : (X × Y) × T => (p.1 + p.1,p.2)
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (X × Y)
    ∀ᶠ n in atTop, ∃ J K : OpenSubgroup G,
      (J : Set G) = e '' (t n • L) ∧ (K : Set G) = e '' (t n • (D '' L)) ∧
      IsCompact (J : Set G) ∧ IsCompact (K : Set G) ∧ K ≤ J ∧
      μ.real (K : Set G) = δ * μ.real (J : Set G) ∧
      (∀ m ∈ J, θ m = m → m ∈ K) ∧ (∀ g ∈ J, g * (θ g)⁻¹ ∈ K) ∧
      ∃ (R S : Type) (_ : CommGroup R) (_ : CommGroup S) (_ : Fintype R) (_ : Fintype S)
        (p : J →* R × S), Function.Surjective p ∧ (∀ g : J, p g = 1 ↔ g.val ∈ K) ∧
        (∀ r, ∃ (g : J) (x : X), x ∈ A ∧ g.val = e (t n • ((x,0),0)) ∧ p g = (r,1)) ∧
        (∀ s, ∃ (g : J) (y : Y), y ∈ B ∧ g.val = e (t n • ((0,y),0)) ∧ p g = (1,s)) ∧
        (Fintype.card R : ℝ) ^ 2 * δ = m ^ d

end Langlands.Endoscopy.Generic
