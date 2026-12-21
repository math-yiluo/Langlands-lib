import Langlands.Endoscopy.Transfer.Matching
import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram

/-! # Normalized constant terms for one matching pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u v

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {Y V : StableSpace F}

/-- The source parabolic integral, with the same character as the orbital integral. -/
def sourceConstant (L : SourceLevi X M) : X.tests.Test →ₗ[ℂ] M.tests.Test :=
  L.L.chart.constantTest X.D.ω X.D.continuous

/-- Auxiliary parabolic integral with compact and unipotent integration downstairs. -/
def targetConstant (W : TargetLevi Y V) : Y.tests.Test →ₗ[ℂ] V.tests.Test :=
  W.W.constantTest Y.S V.S W.character

/-- An occurrence of a relevant Levi in a single ambient matching problem. -/
structure RelevantLevi (B : LocalMatching X Y) (V : StableSpace F) where
  M : SourceSpace F
  source : SourceLevi X M
  target : TargetLevi Y V
  lower : LocalMatching M V
  compatible : LeviMatching.Compatible source.L target.W B.A lower.A

variable {B : LocalMatching X Y} (D : RelevantLevi B V)

/-- The normalized matching sum of the corresponding source constant term. -/
def RelevantLevi.row (f : X.tests.Test) (p : Regular V.φ) (hp : p ∈ D.lower.N.rows V.E) : ℂ :=
  (D.lower.A.matching D.M.d V.s D.lower.reps).row ⟨p, hp⟩ (sourceConstant D.source f)

/-- A match for the particular source constant term, with no choice of global transfer map. -/
def RelevantLevi.hasTransfer (f : X.tests.Test) : Prop :=
  ∃ k : V.tests.Test, Matches D.lower.A (sourceConstant D.source f) k

/-- Local constancy of the stable orbital integrals in the Levi. -/
def StableLocal (V : StableSpace F) : Prop :=
  ∀ k : V.tests.Test, IsLocallyConstant (fun p : Regular V.φ => V.tests.orbital p k)

end Data

/-- Descent of a matching pair to individual Levi occurrences, the sum over a finite
family of relevant occurrences and vanishing for empty ambient matching loci. -/
def ConstantTermStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F) (Y V : StableSpace F)
    (B : LocalMatching X Y) (f : X.tests.Test) (g : Y.tests.Test), Matches B.A f g →
    (∀ D : RelevantLevi B V,
      (∀ p (hp : p ∈ D.target.W.commonRows B.N D.lower.N),
        V.tests.orbital p (targetConstant D.target g) = D.row f p hp.1) ∧
      (Dense (D.target.W.commonRows B.N D.lower.N) → StableLocal V →
        (D.hasTransfer f ↔ Matches D.lower.A (sourceConstant D.source f)
          (targetConstant D.target g)))) ∧
    (∀ (I : Type v) (s : Finset I) (D : I → RelevantLevi B V) (w : I → ℂ),
      StableLocal V → (∀ i ∈ s, Dense ((D i).target.W.commonRows B.N (D i).lower.N)) →
      (∀ i ∈ s, (D i).hasTransfer f) →
      ∀ p (hp : ∀ i ∈ s, p ∈ (D i).lower.N.rows V.E),
        V.tests.orbital p (∑ i ∈ s, w i • targetConstant (D i).target g) =
          ∑ i ∈ s.attach, w i.val * (D i.val).row f p (hp i.val i.property)) ∧
    ∀ W : TargetLevi Y V,
      (∀ p : W.W.up.regular, W.W.up.ambient p ∈ B.N.rows Y.E →
        B.N.locus Y.E (W.W.up.ambient p) = ∅) →
      (∀ p ∈ W.W.ambientRows B.N, V.tests.orbital p (targetConstant W g) = 0) ∧
      (Dense (W.W.ambientRows B.N) → StableLocal V → V.tests.classOf (targetConstant W g) = 0)

end Langlands.Endoscopy.Transfer
