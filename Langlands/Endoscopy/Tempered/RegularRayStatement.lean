import Langlands.Endoscopy.Tempered.OrbitalLimitStatement
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement

/-! # Regular nilpotent limits along a square ray -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter ActionOrbital

universe g y f i o k

section
variable {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MulAction G Y]

/-- Dilate the arguments of the tests by `s^(2n)`, keeping the original
quotient spaces, and scale the row by the regular discriminant power. -/
def OrbitRow.ray (A : OrbitRow μ Y) (d : ℕ) (s : Fˣ) (n : ℕ) : Distribution Y :=
  (dilationRadius s ^ d) ^ n • A.value.comp (scalarDilation (((s ^ 2) ^ n)⁻¹)).toLinearMap

/-- Quotient volume cut out by a neighborhood after square dilation. -/
def OrbitTerm.slice (T : OrbitTerm μ Y) (s : Fˣ) (n : ℕ) (U : Set Y) : ℂ :=
  letI := T.space
  (T.ν.real {q | (s ^ 2) ^ n • orbitFunction G T.x id q ∈ U} : ℂ)

/-- An isolating compact open patch for each regular orbit. One incident
term has the indicated weight and normalized volume. Every other orbit
in the row eventually misses the patch. -/
def OrbitRow.RegularSlices {I : Type i} {O : Type o} (A : OrbitRow μ Y)
    (D : CharacterGerm.{i,y,o,k} I Y O) (s : Fˣ) (Δ : O → ℂ) : Prop :=
  ∀ r, ∃ (U : Set Y) (ho : IsClopen U) (hk : IsCompact U) (j : Fin A.count) (a m : ℂ),
    m ≠ 0 ∧ D.regular r (Hecke.TestFunction.characteristic ho hk) = m ∧
    (∀ p, p ≠ r → D.regular p (Hecke.TestFunction.characteristic ho hk) = 0) ∧
    (A.term j).weight = Δ r * a ∧
    ∀ᶠ n in atTop,
      a * (dilationRadius s ^ D.dim) ^ n * (A.term j).slice s n U = m ∧
      ∀ i, i ≠ j → ∀ g : G, (s ^ 2) ^ n • (g⁻¹ • (A.term i).x) ∉ U

end

/-- Concentration and the shift derive from the invariant map, quotient
measures and square dilation. Only the designated regular slices have to
be computed locally. -/
def RegularRayStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y] [ContinuousSMul G Y]
    [SMulCommClass G F Y] {I : Type i} {O : Type o} [Fintype O]
    (A : OrbitRow μ Y) (D : CharacterGerm.{i,y,o,k} I Y O) (s : Fˣ) (Δ : O → ℂ)
    {b : ℕ} (χ : Y → Fin b → F),
    letI := t2Space_of_finiteDimensional F Y
    Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius s‖ < 1 →
    Continuous χ → (∀ (g : G) y, χ (g • y) = χ y) → D.FiniteCone G (χ ⁻¹' {χ 0}) →
    (∀ r, SquareHomogeneous F (D.regular r) D.dim) →
    (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
    A.RegularSlices D s Δ → ∀ φ,
      Tendsto (fun n => A.ray D.dim s n φ) atTop (𝓝 (∑ r, Δ r * D.regular r φ))

end Langlands.Endoscopy.Tempered
