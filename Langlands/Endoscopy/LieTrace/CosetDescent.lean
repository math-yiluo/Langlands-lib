import Langlands.Endoscopy.LieTrace.ColumnSpan

/-! # A local criterion for Howe finiteness by descent on normalized cosets -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Filter
open scoped _root_.Topology
universe u v

/-- A compact open additive subgroup, used as a period for tests. -/
structure CosetLevel (V : Type u) [AddCommGroup V] [TopologicalSpace V] where
  group : AddSubgroup V
  isOpen : IsOpen (group : Set V)
  isCompact : IsCompact (group : Set V)

variable {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat V))

/-- The values of the family on the characteristic test of a coset. -/
def cosetValues (L : CosetLevel V) (x : V) : I → ℂ :=
  LinearMap.pi D (latticeCosetTest L.group L.isOpen L.isCompact x)

/-- Around a nonzero normalized center one may refine the period. The recurrence at the
refined level reduces the scale by one. Directions leaving the neighborhood must lie
in a compact set of strictly smaller complexity. -/
def CosetDescent (d : ℕ → V ≃ₜ+ V) (r : V → ℕ) : Prop :=
  ∀ z : V, z ≠ 0 → ∀ L : CosetLevel V,
    ∃ (M : CosetLevel V) (U K : Set V), M.group ≤ L.group ∧ U ∈ 𝓝 z ∧ IsCompact U ∧
      IsCompact K ∧ (∀ w ∈ K, w ≠ 0 ∧ r w < r z) ∧
      ∀ᶠ n in atTop, ∀ x, d (n + 1) x ∈ U →
        cosetValues D M x ∈ Submodule.span ℂ (cosetValues D M '' (d n ⁻¹' (U ∪ K)))

/-- Descent in the scale and in the direction complexity implies simultaneous finite
rank on tests invariant under any open additive subgroup. -/
def CosetDescentStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat V))
    (d : ℕ → V ≃ₜ+ V) (r : V → ℕ), Nonempty (CosetLevel V) →
    (∀ x, d 0 x = x) → (∀ n x, d (n + 1) x = d 1 (d n x)) →
    (∀ x, Tendsto (fun n => d n x) atTop (𝓝 0)) →
    CosetDescent D d r → HoweFinite D

end Langlands.Endoscopy.LieTrace
