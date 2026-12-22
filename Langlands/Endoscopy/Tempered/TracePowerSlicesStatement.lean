import Langlands.Endoscopy.Tempered.AdjointSlicesStatement

/-! # Regular slices with weighted trace invariants -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter NormedSpace

universe f g y v i o k

/-- A weighted power basis at the regular points and a single covered
invariant fiber suffice for the slice calculation with compatible measures. -/
def TracePowerSlicesStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    {n : ℕ} [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
    (db : Measure (Fin n → F)) [db.IsAddHaarMeasure]
    (i : Y →L[F] R) (ρ : G →* R) (e : OpenPartialHomeomorph Y G)
    (t : R →ₗ[F] F) (u : Fin n → R) (k : Fin n → ℕ) (s : Fˣ)
    {I : Type i} {O : Type o} (A : OrbitRow μ Y) (D : CharacterGerm.{i,y,o,k} I Y O)
    (N : O → OrbitTerm μ Y) (Δ c : O → ℂ) (a : Fin A.count → ℂ) (b : Fin n → F),
    let _ : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
    let X := fun j => (A.term j).x
    let x := fun r => (N r).x
    let v := fun w j => u j * i w ^ k j
    let χ := fun w j => t (u j * i w ^ (k j + 1))
    let mass := fun (T : OrbitTerm μ Y) (d : ℂ) =>
      ∀ C : (Fin n → F) →L[F] Y, (∀ z, i (C z) = ∑ j, z j • v T.x j) → T.FrameMass e C db d
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source → e 0 = 1 →
    (∀ m ∈ e.source, ρ (e m) = exp (i m)) →
    (∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹) →
    (∀ a b, t (a * b) = t (b * a)) → (∀ y, (∀ z, t (i y * i z) = 0) → y = 0) →
    (∀ w j, Commute (u j) (i w)) → (∀ g j, Commute (u j) (ρ g)) →
    (∀ w j, v w j ∈ i.range) →
    (∀ r z, i (x r) * i z - i z * i (x r) ∈ i.range) →
    (∀ r, LinearIndependent F (v (x r))) →
    (∀ r z, Commute (i z) (i (x r)) → i z ∈ Submodule.span F (Set.range (v (x r)))) →
    (∀ r, D.regular r = (N r).integral) →
    (∀ r l, ∀ g : G, g • x r = x l → r = l) →
    (∀ j l, ∀ g : G, g • X j = X l → j = l) →
    (∀ r, ∃ g : G, (s ^ 2) • (g • x r) = x r) →
    ‖(s : F)‖ < 1 → D.dim = ∑ j, 2 * k j → 0 < A.count →
    (∀ j, χ (X j) = b) → (∀ y, χ y = b → ∃ j, ∃ g : G, g⁻¹ • X j = y) →
    (∀ r, c r ≠ 0 ∧ mass (N r) (c r)) → (∀ j, mass (A.term j) (a j)) →
    (∀ r j, x r ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) →
      (A.term j).weight = Δ r * (a j / c r)) →
    Continuous χ ∧ (∀ (g : G) z, χ (g • z) = χ z) ∧ A.RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
