import Langlands.Endoscopy.Tempered.LocalHoweStatement

/-! # Vanishing and descent on a compact shell -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation HarmonicAnalysis.Distribution

universe g

/-- Uniform vanishing on all lattice cosets that can be scaled into a given
compact set disjoint from the cone by a nonnegative power of `p`. -/
def ConicVanishing {F : Type} [Field F] {Y : Type} [AddCommGroup Y] [Module F Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (p : Fˣ) (N : Set Y) (R : ℕ → Distribution Y) : Prop :=
  ∀ C : Set Y, IsCompact C → Disjoint C N →
    ∀ (M : AddSubgroup Y) (ho : IsOpen (M : Set Y)) (hc : IsCompact (M : Set Y)),
      ∀ᶠ n in atTop, ∀ (h : ℕ) (x : Y), (∀ y ∈ M, p ^ h • (x + y) ∈ C) →
        R n (latticeCosetTest M ho hc x) = 0

/-- In a neighborhood of each cone direction in the shell, decrease the
radius of a coset test by one power of `p` using only a compact set of
acting elements and a fixed translation level. -/
def ShellAverages (G : Type g) [Group G] [TopologicalSpace G]
    {F : Type} [Field F] [TopologicalSpace F] {Y : Type} [AddCommGroup Y] [Module F Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul F Y]
    [MulAction G Y] [ContinuousSMul G Y] (p : Fˣ) (N A : Set Y)
    (L : AddSubgroup Y) (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y)) : Prop :=
  ∀ z ∈ A \ (Homeomorph.smul p '' A), z ∈ N →
    ∃ V ∈ 𝓝 z, ∃ K : Set G, IsCompact K ∧
      ∃ M : AddSubgroup Y, IsOpen (M : Set Y) ∧ IsCompact (M : Set Y) ∧
        ∀ᶠ h : ℕ in atTop, ∀ x : Y, p ^ (h + 1) • x ∈ V →
          ∃ f ∈ latticeInvariantTests L, (∀ y : Y, f y ≠ 0 → p ^ h • y ∈ A) ∧
            ∀ T : Distribution Y,
              (∀ g ∈ K, ∀ φ ∈ latticeInvariantTests M,
                pushforward (Homeomorph.smul g) T φ = T φ) →
              T f = T (latticeCosetTest L ho hc x)

/-- A single contracting scalar, compact open neighborhood of zero and
translation level suffice for descent. -/
def ShellDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y : Type} [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [MulAction G Y] [ContinuousSMul G Y]
    (p : Fˣ) (N A : Set Y) (L : AddSubgroup Y) (ho : IsOpen (L : Set Y))
    (hc : IsCompact (L : Set Y)) (R : ℕ → Distribution Y),
    letI := IsModuleTopology.isTopologicalAddGroup F Y
    Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
    IsClosed N → IsCompact A → IsOpen A → 0 ∈ A →
    LatticeInvariance G R → ConicVanishing p N R →
    ShellAverages G p N A L ho hc → LocalHoweBounds N R

end Langlands.Endoscopy.Tempered
