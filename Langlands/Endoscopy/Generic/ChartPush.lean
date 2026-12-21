import Langlands.Endoscopy.Generic.FactoredPush
import Langlands.Endoscopy.Generic.LatticeQuotient

/-! # Compact twisted descent in a split chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter Hecke.TestFunction
open scoped Pointwise _root_.Topology Asymptotics
universe g h w

/-- The compact tensor identity from the shape of two compact types in compatible
charts, factorization, first-factor intertwining and a quadratic conductor. -/
def ChartPushStatement : Prop :=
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
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (e : OpenPartialHomeomorph ((X × Y) × T) G) (f : OpenPartialHomeomorph T H)
    (A : AddSubgroup X) (B : AddSubgroup Y) (Z : AddSubgroup T) (t : ℕ → Fˣ) (d : ℕ)
    {N : Type w} [NormedRing N] (ρ : G →* N) (b : ℝ) (U Q : Subgroup G) (χ : U →* ℂˣ),
    let L := ((A : Set X) ×ˢ (B : Set Y)) ×ˢ (Z : Set T)
    let D := fun p : (X × Y) × T => (p.1 + p.1,p.2)
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (X × Y)
    let r := Real.sqrt (m ^ d) / Real.sqrt δ
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P → V ∈ 𝓝 (1 : H) →
    Continuous θ → Function.Involutive θ → Function.Injective ι → (∀ h, θ (ι h) = ι h) →
    ChartAddition F e → (∀ᶠ p in 𝓝 (0 : (X × Y) × T), θ (e p) = e (-p.1,p.2)) →
    0 ∈ f.source → (∀ᶠ z in 𝓝 (0 : T), ι (f z) = e (0,z)) →
    IsCompact (A : Set X) → IsOpen (A : Set X) → IsCompact (B : Set Y) → IsOpen (B : Set Y) →
    IsCompact (Z : Set T) → IsOpen (Z : Set T) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    Module.finrank F Y = Module.finrank F X + d → 0 < b →
    (fun v => ρ (e v) - 1) =O[𝓝 0] (fun v => v) →
    (∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u) → (∀ q ∈ Q, θ q ∈ Q) →
    ∀ᶠ n in atTop, ∀ (a : G) (C : CompactType μ) (c : CompactType ν),
      let x := MulAut.conj a
      θ a = a → (C.K : Set G) = x '' (e '' (t n • (D '' L))) →
      (c.K : Set H) = f '' (t n • (Z : Set T)) → C.Factored U χ Q →
      (∀ y ∈ A, x (e (t n • ((y,0),0))) ∈ U) → (∀ y ∈ B, x (e (t n • ((0,y),0))) ∈ Q) →
      (∀ g ∈ e '' (t n • L), x g ∈ U → C.Intertwines (x g) → x g ∈ C.K) →
      (∀ k : C.K, ‖ρ (x.symm k) - 1‖ ≤ b * ‖(t n : F)‖ ^ 2 → C.η k = 1) →
      (∀ (j : c.K) (k : C.K), k.val = x (ι j) → C.η k = c.η j) →
      C.Invariant θ ∧ 0 < r ∧ ∃ v : SchwartzBruhat G,
        (r : ℂ) * Distribution.ofMeasure μ v = 1 ∧
        P v c.f = pullback (twistedTranslation θ a) C.f

end Langlands.Endoscopy.Generic
