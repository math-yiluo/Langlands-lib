import Langlands.Endoscopy.Tempered.RegularRayStatement
import Langlands.Analysis.Local.QuotientCosetVolume

/-! # Regular orbital slices from local sections of the invariant map -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter QuotientIntegration MulAction

universe g y f i o k b

/-- The mass of the part of the stabilizer carried into `K` by conjugation
with `g⁻¹`, using a Haar measure compatible with the given orbit term. -/
def OrbitTerm.IntersectionMass {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] (T : OrbitTerm μ Y)
    (K : Subgroup G) (g : G) (c : ℂ) : Prop :=
  letI := T.space
  letI := T.borel
  let H := stabilizer G T.x
  ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : MeasurableMul H)
    (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant),
      IsCompatible H μ dh T.ν ∧ (dh.real (conjugateIntersection H K g) : ℂ) = c

/-- A local section up to compact conjugacy and a law for stabilizer
volumes supply the regular slices for a whole row of rational orbits. -/
def SectionSlicesStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} {O : Type o} (A : OrbitRow μ Y) (D : CharacterGerm.{i,y,o,k} I Y O)
    (s : Fˣ) (Δ : O → ℂ) (N : O → OrbitTerm μ Y) {B : Type b} (χ : Y → B),
    (∀ r, D.regular r = (N r).integral) →
    (∀ r t, ∀ g : G, g • (N r).x = (N t).x → r = t) →
    (∀ i j, ∀ g : G, g • (A.term i).x = (A.term j).x → i = j) →
    (∀ (g : G) y, χ (g • y) = χ y) →
    (∀ r t, χ (N r).x = χ (N t).x) →
    (∀ n : ℕ, ∀ i j, χ ((s ^ 2) ^ n • (A.term i).x) = χ ((s ^ 2) ^ n • (A.term j).x)) →
    (∀ r, ∃ (K : Subgroup G) (η : B → Y) (j : Fin A.count) (a c : ℂ),
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ η (χ (N r).x) = (N r).x ∧
      (∀ᶠ y in 𝓝 (N r).x, ∃ k ∈ K, k • η (χ y) = y) ∧
      Tendsto (fun n : ℕ => η (χ ((s ^ 2) ^ n • (A.term j).x))) atTop (𝓝 (N r).x) ∧
      (A.term j).weight = Δ r * a ∧ c ≠ 0 ∧ (N r).IntersectionMass K 1 c ∧
      ∀ᶠ n : ℕ in atTop, ∃ g : G,
        (s ^ 2) ^ n • (g⁻¹ • (A.term j).x) = η (χ ((s ^ 2) ^ n • (A.term j).x)) ∧
        (A.term j).IntersectionMass K g (a * (dilationRadius s ^ D.dim) ^ n * c)) →
    A.RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
