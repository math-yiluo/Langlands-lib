import Langlands.Endoscopy.Tempered.RegularRayStatement

/-! # Incidence of an orbital row with a section along a square ray -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter

universe f g y b i

/-- Coverage of the invariant fiber gives a single eventual incident orbit
when an element of the group compensates for one dilation at the base point. -/
def RaySectionStatement : Prop :=
  ∀ {F : Type f} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {B : Type b} [TopologicalSpace B] {I : Type i} (X : I → Y) (s : Fˣ) (x : Y)
    (χ : Y → B) (η : B → Y) (b : ℕ → B),
    (∃ t : G, (s ^ 2) • (t • x) = x) →
    (∀ g : G, ∀ y, χ (g • y) = χ y) →
    (∀ y z, χ y = χ z → χ ((s ^ 2) • y) = χ ((s ^ 2) • z)) →
    (∀ n i, χ ((s ^ 2) ^ n • X i) = b n) → Tendsto b atTop (𝓝 (χ x)) →
    (∀ᶠ n in atTop, ∀ y, χ y = b n → ∃ i, ∃ g : G, (s ^ 2) ^ n • (g⁻¹ • X i) = y) →
    η (χ x) = x → ContinuousAt η (χ x) → (∀ᶠ z in 𝓝 (χ x), χ (η z) = z) →
    (∀ᶠ y in 𝓝 x, ∃ k : G, k • η (χ y) = y) →
    Tendsto (fun n => η (b n)) atTop (𝓝 x) ∧
      ∃ j, ∀ᶠ n in atTop, ∃ g : G, (s ^ 2) ^ n • (g⁻¹ • X j) = η (b n)

end Langlands.Endoscopy.Tempered
