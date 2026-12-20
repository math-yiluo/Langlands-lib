import Langlands.Endoscopy.Generic.SliceDifferential
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Compact subgroups in a split chart for an involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped Pointwise _root_.Topology
universe g

/-- Doubling the moving part of a split lattice gives the smaller group
for twisted descent, including the Haar factor in residue characteristic two. -/
def TwistedLatticeStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
    [IsUltrametricDist M] [ProperSpace M]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (θ : MulAut G) (e : OpenPartialHomeomorph (M × T) G)
    (L : AddSubgroup (M × T)) (t : ℕ → Fˣ),
    ChartAddition F e → (∀ᶠ p in 𝓝 (0 : M × T), θ (e p) = e (-p.1,p.2)) →
    IsCompact (L : Set (M × T)) → IsOpen (L : Set (M × T)) → (∀ p ∈ L, (p.1,0) ∈ L) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    let D := fun p : M × T => (p.1 + p.1,p.2)
    let δ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ Module.finrank F M
    ∀ᶠ n in atTop, ∃ J K : OpenSubgroup G,
      (J : Set G) = e '' (t n • (L : Set (M × T))) ∧
      (K : Set G) = e '' (t n • (D '' (L : Set (M × T)))) ∧
      IsCompact (J : Set G) ∧ IsCompact (K : Set G) ∧ K ≤ J ∧
      μ.real (K : Set G) = δ * μ.real (J : Set G) ∧
      (∀ m ∈ J, θ m = m → m ∈ K) ∧
      (∀ g ∈ J, ∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧
      (∀ g ∈ J, g * (θ g)⁻¹ ∈ K)

end Langlands.Endoscopy.Generic
