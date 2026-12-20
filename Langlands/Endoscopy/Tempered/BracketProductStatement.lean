import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement

/-! # Quadratic multiplication in Whittaker coordinates -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered

universe g y

/-- The product law in a chart, through degree two. `c` represents the
half-bracket, `S` bounds the quadratic terms and `J` bounds all remaining
errors. The two bounds are separate to allow residue characteristic two. -/
structure QuadraticChart {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y G) (M S J : AddSubgroup Y) (c : Y →+ Y →+ Y) : Prop where
  source : (M : Set Y) ⊆ e.source
  inverse : ∀ m ∈ M, e (-m) = (e m)⁻¹
  alternating : ∀ x, c x x = 0
  nested : J ≤ S
  quadratic : ∀ m ∈ M, ∀ n ∈ M, c m n ∈ S
  cubic : ∀ m ∈ M, ∀ s ∈ S, c m s ∈ J
  product : ∀ m ∈ M, ∀ n ∈ M, ∃ w ∈ M,
    e w = e m * e n ∧ w - (m + n + c m n) ∈ J

/-- Construct the compact open subgroup and verify the deep character and
conjugation formulas using one quadratic product law. The two factors are
specified on the lattice before conjugation by `a`. -/
def BracketProductStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (χ : U →* ℂˣ) (P : Subgroup G) (a : G)
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (e : OpenPartialHomeomorph Y G) (L M Z S J : AddSubgroup Y)
    (b c : Y →+ Y →+ Y) (q : Y →+ Y) (α : AddChar Y ℂˣ),
    QuadraticChart e M S J c → (∀ m n, b m n = c m n + c m n) →
    IsOpen (L : Set Y) → IsCompact (M : Set Y) →
    (∀ x ∈ L, ∃ m ∈ M, m + m = x) → (∀ s ∈ S, ∃ l ∈ L, l + l = s) →
    (∀ m, (∀ x ∈ L, α (b m x) = 1) ↔ m ∈ L ⊔ Z) → (∀ j ∈ J, α j = 1) →
    (∀ l ∈ L, q l ∈ L) → (∀ z ∈ Z, q z = 0) →
    (∀ x ∈ L, ∃ r ∈ L, ∃ s ∈ L,
      a * e r * a⁻¹ ∈ U ∧ a * e s * a⁻¹ ∈ P ∧ e x = e r * e s) →
    (∀ r ∈ L, ∀ u : U, a * e r * a⁻¹ = u.val → q r = r ∧ (χ u)⁻¹ = α r) →
    (∀ s ∈ L, a * e s * a⁻¹ ∈ P → q s = 0 ∧ α s = 1) →
    ∃ K : OpenSubgroup G, WhittakerCoordinates U χ P K a e L M Z J b α

end Langlands.Endoscopy.Tempered
