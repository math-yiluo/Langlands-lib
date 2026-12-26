import Langlands.Endoscopy.Generic.CoupledRows
import Langlands.Endoscopy.Generic.OrbitCalibration
import Langlands.Endoscopy.Tempered.RegularRayStatement

/-! # Principal regular slices from a single patch -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory MulAction Filter
open scoped NNReal
universe g i o k

/-- Propagate a single regular slice by symmetries of the row and the regular
orbits, either allowing positive renormalization or preserving the measures. -/
def PrincipalSlicesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    {I : Type i} {O : Type o} (A : OrbitRow μ Y) (D : CharacterGerm.{i,0,o,k} I Y O)
    (N : O → OrbitTerm μ Y) (s : Fˣ) (r₀ : O) (δ : ℂ) (j : Fin A.count)
    (U : Set Y) (ho : IsClopen U) (hk : IsCompact U),
    let φ := Hecke.TestFunction.characteristic ho hk
    (∀ r, D.regular r = (N r).integral) → ‖δ‖ = 1 →
    D.regular r₀ φ ≠ 0 → (∀ p, p ≠ r₀ → D.regular p φ = 0) →
    (∀ᶠ n in atTop,
      (A.term j).weight * (dilationRadius s ^ D.dim) ^ n * (A.term j).slice s n U =
        δ * D.regular r₀ φ ∧
      ∀ l, l ≠ j → ∀ g : G, (s ^ 2) ^ n • (g⁻¹ • (A.term l).x) ∉ U) →
    ((∀ r, r ≠ r₀ → ∃ (c : G ≃ₜ* G) (E : Y ≃L[F] Y) (σ : Equiv.Perm O)
        (τ : Equiv.Perm (Fin A.count)),
        σ r₀ = r ∧ μ.map c = μ ∧ (∀ (g : G) y, E (g • y) = c g • E y) ∧
        (∀ p, E (N p).x ∈ orbit G (N (σ p)).x) ∧
        (∀ l, E (A.term l).x ∈ orbit G (A.term (τ l)).x) ∧ (A.term (τ j)).weight ≠ 0) →
      ∃ (a : O → ℝ≥0) (Δ : O → ℂ), a r₀ = 1 ∧ Δ r₀ = δ ∧ (∀ r, a r ≠ 0) ∧
        (∀ r, ‖Δ r‖ = 1) ∧
        A.RegularSlices { D with regular := fun r => (a r : ℂ) • D.regular r } s Δ) ∧
    ((∀ r, r ≠ r₀ → ∃ (c : G ≃ₜ* G) (E : Y ≃L[F] Y) (σ : Equiv.Perm O),
        σ r₀ = r ∧ (∀ (g : G) y, E (g • y) = c g • E y) ∧
        (∀ p, ∃ h : G, E (N p).x = h⁻¹ • (N (σ p)).x ∧ OrbitTransport (N p) (N (σ p)) c h) ∧
        RowTransport A A c E 1) → A.RegularSlices D s (fun _ => δ))

end Langlands.Endoscopy.Generic
