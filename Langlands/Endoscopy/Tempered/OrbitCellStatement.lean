import Langlands.Endoscopy.ActionOrbital
import Langlands.Endoscopy.Tempered.GermDilationStatement
import Langlands.HarmonicAnalysis.Distribution.TopologicalSupport

/-! # Isolating a regular orbital integral by shrinking a translated lattice -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
  QuotientIntegration MulAction ActionOrbital

universe f y g

/-- The image of `L` under multiplication by `t`. -/
def scaledSubgroup {F : Type f} [Field F] {Y : Type y} [AddCommGroup Y] [Module F Y]
    (L : AddSubgroup Y) (t : Fˣ) : AddSubgroup Y where
  carrier := {y | t⁻¹ • y ∈ L}
  add_mem' := by
    intro a b ha hb
    change t⁻¹ • (a + b) ∈ L
    rw [smul_add]
    exact L.add_mem ha hb
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    change t⁻¹ • (-a) ∈ L
    rw [smul_neg]
    exact L.neg_mem ha

/-- A normalized stabilizer quotient and a description of small pieces of
the orbit by compact open subgroups with given Haar volume exponents. -/
def OrbitPatch (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {Y : Type y} [TopologicalSpace Y]
    [MulAction G Y] (x : Y) (D : Distribution Y) (d : ℕ)
    (a : ℕ → ℂ) (P : ℕ → Set Y) : Prop :=
  let H := stabilizer G x
  ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : MeasurableMul H)
    (_ : MeasurableSpace (LeftQuotient H)) (_ : BorelSpace (LeftQuotient H))
    (dg : Measure G) (_ : dg.IsHaarMeasure) (dh : Measure H) (_ : dh.IsHaarMeasure)
    (_ : dh.IsMulRightInvariant) (ν : Measure (LeftQuotient H)) (m : ℕ),
    IsCompatible H dg dh ν ∧
    (∀ φ : SchwartzBruhat Y, D φ = orbitalIntegral G x ν φ) ∧
    ∀ᶠ n in atTop, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      (∀ g : G, g⁻¹ • x ∈ P n ↔ ∃ k ∈ K, k⁻¹ • x = g⁻¹ • x) ∧
      (dg.real (K : Set G) : ℂ) = a n ^ (m + d) ∧
      (dh.real {h : H | (h : G) ∈ K} : ℂ) = a n ^ m

/-- Square dilation recovers a unit orbital integral from a normalized
orbit patch. The same dual cells eventually miss any homogeneous
distribution whose support avoids the center of the patch. -/
def OrbitCellStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G Y]
    (x : Y) (D : Distribution Y) (d : ℕ) (L : AddSubgroup Y) (t : ℕ → Fˣ),
    letI := t2Space_of_finiteDimensional F Y
    let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
    let A := hB.annihilator (L : Set Y)
    let P := fun n => {y : Y | y - x ∈ scaledSubgroup A (t n)}
    let S := fun n => {y : Y | y - (t n ^ 2)⁻¹ • x ∈
      hB.annihilator (scaledSubgroup L (t n) : Set Y)}
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) → SquareHomogeneous F D d →
    OrbitPatch G x D d (fun n => dilationRadius (t n)) P →
    (∀ U ∈ 𝓝 (0 : Y), ∀ᶠ n in atTop,
      IsOpen (scaledSubgroup L (t n) : Set Y) ∧ IsCompact (scaledSubgroup L (t n) : Set Y) ∧
      (scaledSubgroup L (t n) : Set Y) ⊆ U) ∧
    (∀ᶠ n in atTop, ∀ φ : SchwartzBruhat Y, (∀ y, φ y = unitTest (S n) y) → D φ = 1) ∧
    ∀ (D' : Distribution Y) (d' : ℕ), SquareHomogeneous F D' d' → x ∉ D'.support →
      ∀ᶠ n in atTop, ∀ φ : SchwartzBruhat Y, (∀ y, φ y = unitTest (S n) y) → D' φ = 0

end Langlands.Endoscopy.Tempered
