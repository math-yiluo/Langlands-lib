import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Selection of the incident rational orbit by a regular slice -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis

universe g f i o k

/-- An incident-weight criterion for regular slices determines which
rational orbit contributes and computes the coefficients for all weights. -/
def IncidentChoiceStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} {O : Type o} (A : OrbitRow μ Y) (D : CharacterGerm.{i,0,o,k} I Y O)
    (N : O → OrbitTerm μ Y) (s : Fˣ) (u : Fin A.count → ℂ),
    let x := fun r => (N r).x
    let X := fun j => (A.term j).x
    let incident := fun r j => x r ∈ closure (Set.range
      (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j)))
    (∀ r, D.regular r = (N r).integral) →
    (∀ r, ∃ g : G, (s ^ 2) • (g • x r) = x r) →
    (∀ w : Fin A.count → ℂ, ∀ Δ : O → ℂ,
      (∀ r j, incident r j → w j = Δ r * u j) → (A.withWeights w).RegularSlices D s Δ) →
    ∃ J : O → Fin A.count,
      (∀ r j, incident r j ↔ j = J r) ∧ (∀ r, u (J r) ≠ 0) ∧
      (∀ w, (A.withWeights w).RegularSlices D s (fun r => w (J r) / u (J r))) ∧
      ∀ (r : O) (w : Fin A.count → ℂ),
        (∃ j, incident r j ∧ w j = u j) → w (J r) / u (J r) = 1

end Langlands.Endoscopy.Tempered
