import Langlands.Endoscopy.Tempered.LatticeTestStatement
import Langlands.Endoscopy.Generic.CompactStabilityStatement
import Mathlib.Algebra.Group.AddChar

/-! # Conjugation phases from a self-dual bracket lattice -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic HarmonicAnalysis MeasureTheory

universe g y

/-- An exponential chart at a fixed level. `L` is the test lattice, `M` is
a larger lattice of conjugators and `Z` is the radical of the orbit form.
The additive character `α` uses the sign of the inverse compact character.
The two linearization errors are measured in `J`, inside its kernel. -/
structure BracketChart {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} (C : CompactType μ) (a : G)
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y G) (L M Z J : AddSubgroup Y)
    (b : Y →+ Y →+ Y) (α : AddChar Y ℂˣ) : Prop where
  isOpen : IsOpen (L : Set Y)
  compact : IsCompact (M : Set Y)
  half : ∀ x ∈ L, ∃ u ∈ M, u + u = x
  skew : ∀ x y, b x y = -b y x
  dual : ∀ m, (∀ x ∈ L, α (b m x) = 1) ↔ m ∈ L ⊔ Z
  error : ∀ x ∈ J, α x = 1
  inverse : ∀ m ∈ M, e (-m) = (e m)⁻¹
  image : ∀ g : G, a * g * a⁻¹ ∈ C.K ↔ g ∈ e '' (L : Set Y)
  deep : ∀ x ∈ L, (∃ l ∈ L, x - (l + l) ∈ Z) →
    ∀ k : C.K, k.val = a * e x * a⁻¹ → (C.η k)⁻¹ = α x
  linearize : ∀ m ∈ M, ∀ x ∈ L, ∃ y ∈ L, ∃ v ∈ L,
    e y = e m * e x * (e m)⁻¹ ∧ e v = e y * (e x)⁻¹ ∧
    (∃ l ∈ L, v - (l + l) ∈ Z) ∧ y - (b m x + x) ∈ J ∧ v - b m x ∈ J

/-- The finite conjugation average uses the additive quotient of `M`
by `L`. An intertwiner in this range has logarithm in `L` modulo `Z`.
In directions cut out by a projection killing `Z` it lies in the compact
subgroup itself. -/
def BracketPhaseStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {μ : Measure G} (C : CompactType μ) (a : G)
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (e : OpenPartialHomeomorph Y G) (L M Z J : AddSubgroup Y)
    (b : Y →+ Y →+ Y) (α : AddChar Y ℂˣ),
    BracketChart C a e L M Z J b α →
    CommonPhase.{g,y,y} e L
      (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a) C.f)
      (fun x => (μ.real (C.K : Set G) : ℂ)⁻¹ * (α x : ℂ)) ∧
    (∀ m ∈ M, C.Intertwines (a * e m * a⁻¹) ↔ m ∈ L ⊔ Z) ∧
    ∀ p : Y →+ Y, (∀ x ∈ L, p x ∈ L) → (∀ z ∈ Z, p z = 0) →
      ∀ m ∈ M, p m = m → C.Intertwines (a * e m * a⁻¹) → a * e m * a⁻¹ ∈ C.K

end Langlands.Endoscopy.Tempered
