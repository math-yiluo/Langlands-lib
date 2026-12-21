import Langlands.Endoscopy.Generic.TwistedLattice
import Mathlib.GroupTheory.Commutator.Basic

/-! # Compact character commutators in a split chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped Pointwise _root_.Topology commutatorElement Asymptotics
universe g w

/-- A quadratic conductor and first-order control in a normed ring imply
both commutator conditions for a twist-invariant compact character. -/
def ChartCommutatorStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
    [IsUltrametricDist M] [ProperSpace M]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (_μ : Measure G) [_μ.IsHaarMeasure] (θ : MulAut G) (e : OpenPartialHomeomorph (M × T) G)
    (L : AddSubgroup (M × T)) (t : ℕ → Fˣ)
    {A : Type w} [NormedRing A] (ρ : G →* A) (c : ℝ),
    ChartAddition F e → (∀ᶠ p in 𝓝 (0 : M × T), θ (e p) = e (-p.1,p.2)) →
    IsCompact (L : Set (M × T)) → IsOpen (L : Set (M × T)) → (∀ p ∈ L, (p.1,0) ∈ L) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) → 0 < c →
    (fun v => ρ (e v) - 1) =O[𝓝 0] (fun v => v) →
    let D := fun p : M × T => (p.1 + p.1,p.2)
    ∀ᶠ n in atTop, ∀ (K : Subgroup G) (η : K →* ℂˣ),
      (K : Set G) = e '' (t n • (D '' (L : Set (M × T)))) →
      (∀ k l : K, θ k.val = l.val → η k = η l) →
      (∀ k : K, ‖ρ k.val - 1‖ ≤ c * ‖(t n : F)‖ ^ 2 → η k = 1) →
      let J := e '' (t n • (L : Set (M × T)))
      (∀ g ∈ J, ∀ m l : K, θ m.val = m.val → l.val = ⁅g,m.val⁆ → η l = 1) ∧
      (∀ g ∈ J, ∀ h ∈ J, ∀ k l : K, l.val = ⁅g,⁅h,k.val⁆⁆ → η l = 1)

end Langlands.Endoscopy.Generic
