import Langlands.Endoscopy.Tempered.IncidentChoiceStatement
import Langlands.Endoscopy.Tempered.NormalizeFrameStatement

/-! # Incident orbits for variable regular frame masses -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Tempered HarmonicAnalysis

universe g f i o k b

/-- Normalize the regular orbit measures, select the unique incident term and
compute its coefficient in the original normalization for every reweighting. -/
def NormalizedIncidentStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} {O : Type o} (A : OrbitRow μ Y) (D : CharacterGerm.{i,0,o,k} I Y O)
    (N : O → OrbitTerm μ Y) (s : Fˣ) {B : Type b} [Zero B] [TopologicalSpace B]
    [MeasurableSpace B] (e : Y → G) (C : Y → B → Y) (db : Measure B)
    (c : O → ℝ) (a : Fin A.count → ℂ),
    let x := fun r => (N r).x
    let X := fun j => (A.term j).x
    let incident := fun r j => x r ∈ closure (Set.range
      (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j)))
    let D' := { D with regular := fun r => (c r : ℂ) • D.regular r,
                        coeff := fun i r => D.coeff i r / (c r : ℂ) }
    (∀ r, D.regular r = (N r).integral) →
    (∀ r, 0 < c r ∧ (N r).FrameMass e (C (x r)) db (c r : ℂ)) →
    (∀ r, ∃ g : G, (s ^ 2) • (g • x r) = x r) →
    (∀ w : Fin A.count → ℂ, ∀ Δ : O → ℂ,
      (∀ r j, incident r j → w j = Δ r * (a j / (c r : ℂ))) →
      (A.withWeights w).RegularSlices D s Δ) →
    (∃ U : O → OrbitTerm μ Y, ∀ r, (U r).x = x r ∧ (U r).FrameMass e (C (x r)) db 1 ∧
      D'.regular r = (U r).integral) ∧
    (∀ (R : OrbitRow μ Y) (Δ : O → ℂ), R.RegularSlices D' s Δ ↔
      R.RegularSlices D s (fun r => Δ r * (c r : ℂ))) ∧
    ∃ J : O → Fin A.count,
      (∀ r j, incident r j ↔ j = J r) ∧ (∀ r, a (J r) ≠ 0) ∧
      (∀ w, (A.withWeights w).RegularSlices D s (fun r => w (J r) / a (J r) * (c r : ℂ))) ∧
      ∀ (r : O) (w : Fin A.count → ℂ),
        (∃ j, incident r j ∧ w j = a j / (c r : ℂ)) → w (J r) / a (J r) * (c r : ℂ) = 1

end Langlands.Endoscopy.Generic
