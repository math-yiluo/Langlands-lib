import Langlands.Endoscopy.Tempered.OrderedCriterionStatement
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Common changes of centralizer measure on an ordered row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Generic Filter MeasureTheory
open scoped _root_.Topology

universe g h i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂ z

set_option maxHeartbeats 2500000 in
/-- The scalar relating compact and self-dual stabilizer measures may be
nontrivial on each of the distinguished rows. The source scalar must be
the product of those on the ordered factors. -/
def TensorMassStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    {H L : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (ν : Measure H)
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] (ρ : Measure L)
    {Y Z N : Type}
    [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [MulAction G Y]
    [AddCommGroup Z] [Module F Z] [TopologicalSpace Z] [IsModuleTopology F Z]
    [MeasurableSpace Z] [T2Space Z] [MulAction H Z]
    [AddCommGroup N] [Module F N] [TopologicalSpace N] [IsModuleTopology F N]
    [MeasurableSpace N] [T2Space N] [MulAction L N] [MulAction (H × L) (Z × N)]
    (u : OpenPartialHomeomorph Y G) (v : OpenPartialHomeomorph Z H)
    (w : OpenPartialHomeomorph N L) (matchTest : SchwartzBruhat G → SchwartzBruhat (H × L) → Prop)
    (dY : Measure Y) {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    (dZ : Measure (Z × N)) {e' : Z × N → Z × N → ℂ} (he' : IsSelfDualBicharacter e')
    {I : Type i₀} {J : Type i₁} {K : Type i₂} {O : Type o₀} {P : Type o₁} {Q : Type o₂}
    (A : CharacterGerm.{i₀,0,o₀,d₀} I Y O) (B : CharacterGerm.{i₁,0,o₁,d₁} J Z P)
    (C : CharacterGerm.{i₂,0,o₂,d₂} K N Q) (a₀ : O) (Δ : O → ℂ),
  letI := IsModuleTopology.isTopologicalAddGroup F Y
  letI := IsModuleTopology.isTopologicalAddGroup F (Z × N)
  ∀ (R : Type z) (X : R → OrbitRow dg Y) (S : R → OrbitRow ν Z)
    (T : R → OrbitRow ρ N) (M : R → OrbitRow (ν.prod ρ) (Z × N))
    (r₁ r₂ : ℕ) (q₀ : R) (c : Fˣ) (b₁ b₂ : ℂ), b₁ ≠ 0 → b₂ ≠ 0 →
    (∀ i, TensorRow (S i) (T i) (M i)) → CosetVolumes X M →
    CosetIntegrals X M dY he dZ he' (Δ a₀)⁻¹ →
    Module.finrank F Y = A.dim + (r₁ + r₂) →
    Module.finrank F Z = B.dim + r₁ → Module.finrank F N = C.dim + r₂ →
    OrbitalNeighborhoods X M F u (v.prod w) A.dim (B.dim + C.dim) matchTest →
    Tendsto (fun m : ℕ => ((c : F) ^ 2) ^ m) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (∀ᶠ m in atTop, ∃ i z w, (X q₀).ray A.dim c m = (z * w : ℂ) • (X i).value ∧
      (S q₀).ray B.dim c m = z • (S i).value ∧ (T q₀).ray C.dim c m = w • (T i).value) →
    (X q₀).RegularSlices A c (fun r => Δ r / (b₁ * b₂)) →
    (S q₀).RegularSlices B c (fun _ => 1 / b₁) →
    (T q₀).RegularSlices C c (fun _ => 1 / b₂) →
    TensorTests.{g,h,i₀,i₁,i₂,o₀,o₁,o₂,d₀,d₁,d₂,z} (F := F) dg ν ρ u v w matchTest
      dY he dZ he' A B C a₀ Δ

end Langlands.Endoscopy.Tempered
