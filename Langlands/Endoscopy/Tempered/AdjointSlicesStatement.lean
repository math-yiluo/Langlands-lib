import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.Endoscopy.Tempered.TransverseSectionStatement

/-! # Regular slices from differential and Haar data for an adjoint action -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter NormedSpace

universe f g y b v i o k

/-- A regular slice criterion in terms of invariant differentials, linear
centralizer coordinates and orbit incidence at the limit. -/
def AdjointSlicesStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [CompleteSpace B] [MeasurableSpace B] [BorelSpace B] (db : Measure B) [db.IsAddHaarMeasure]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    (i : Y →L[F] R) (ρ : G →* R) (e : OpenPartialHomeomorph Y G)
    (χ : Y → B) (C : Y → B →L[F] Y) (s : Fˣ) (L : ℕ → B ≃ₗ[F] B)
    {I : Type i} {O : Type o} (A : OrbitRow μ Y) (D : CharacterGerm.{i,y,o,k} I Y O)
    (N : O → OrbitTerm μ Y) (Δ c : O → ℂ) (a : Fin A.count → ℂ) (b : ℕ → B),
    let _ : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
    let X := fun j => (A.term j).x
    let x := fun r => (N r).x
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source → e 0 = 1 →
    (∀ m ∈ e.source, ρ (e m) = exp (i m)) →
    (∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹) →
    (∀ r, D.regular r = (N r).integral) →
    (∀ r t, ∀ g : G, g • x r = x t → r = t) →
    (∀ j l, ∀ g : G, g • X j = X l → j = l) →
    (∀ r, ∃ t : G, (s ^ 2) • (t • x r) = x r) →
    (∀ (g : G) z, χ (g • z) = χ z) →
    (∀ y z, χ y = χ z → χ ((s ^ 2) • y) = χ ((s ^ 2) • z)) →
    (∀ r, χ (x r) = χ 0) → (∀ n j, χ ((s ^ 2) ^ n • X j) = b n) →
    Tendsto b atTop (𝓝 (χ 0)) →
    (∀ᶠ n in atTop, ∀ y, χ y = b n → ∃ j, ∃ g : G, (s ^ 2) ^ n • (g⁻¹ • X j) = y) →
    (∀ r, ∃ (d : Y →L[F] Y) (q : Y →L[F] B),
      (∀ z, i (d z) = i (x r) * i z - i z * i (x r)) ∧
      HasStrictFDerivAt χ q (x r) ∧ q.range = ⊤ ∧ q.ker ≤ d.range) →
    (∀ r, Function.Injective (C (x r)) ∧ ContinuousAt C (x r) ∧
      ∀ᶠ w in 𝓝 (x r), ∀ z, Commute (i z) (i w) ↔ z ∈ (C w).range) →
    (∀ n j (g : G) v, g • C ((s ^ 2) ^ n • (g⁻¹ • X j)) v = C (X j) (L n v)) →
    (∀ V ∈ 𝓝 (0 : B), ∃ W ∈ 𝓝 (0 : B), ∀ᶠ n in atTop, L n '' W ⊆ V) →
    (∀ n, LinearEquiv.det (L n) = (s ^ D.dim) ^ n) →
    (∀ r, c r ≠ 0 ∧ (N r).FrameMass e (C (x r)) db (c r)) →
    (∀ j, (A.term j).FrameMass e (C (X j)) db (a j)) →
    (∀ r j, x r ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) →
      (A.term j).weight = Δ r * (a j / c r)) →
    A.RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
