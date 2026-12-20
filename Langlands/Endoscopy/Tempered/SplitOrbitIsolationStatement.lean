import Langlands.Endoscopy.Tempered.SplitCoefficientStatement
import Langlands.LocalField.Definitions

/-! # Isolation of a principal nilpotent orbit in split types B and C -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital Tempered
  HarmonicAnalysis HarmonicAnalysis.Distribution

/-- Continuity of conjugation on infinitesimal isometries. -/
theorem continuousAdjointAction (b : Family) (n : ℕ) (F : Type) [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] :
    letI := adjointAction b n F
    ContinuousSMul (points b n F) (lieSpace b n F) := by
  let _ := adjointAction b n F
  have h : Continuous (fun g : points b n F => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  constructor
  apply Continuous.subtype_mk
  exact ((h.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (h.comp continuous_fst.inv)

/-- The distribution on a principal nilpotent orbit is invariant, homogeneous,
and admits a test in every neighborhood of the chosen representative which
simultaneously kills the orbital distributions of all other nilpotents. -/
def SplitOrbitIsolationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := t2Space_of_finiteDimensional F F
    ∀ (b : Family) (n : ℕ) (c : Fin n → F), (∀ i, c i ≠ 0) →
    let G := points b n F
    let X := lieSpace b n F
    letI := adjointAction b n F
    letI := continuousAdjointAction b n F
    ∀ (Y : X), Y.val = ∑ i : Fin n, c i • negativeSimple b F i →
    let H := stabilizer G Y
    ∀ [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      IsFiniteMeasureOnCompacts (ν.map (orbitFunction G Y id)) ∧
      ∃ D : Distribution X, (∀ f : SchwartzBruhat X, D f = orbitalIntegral G Y ν f) ∧
        (∀ g : G, pushforward (Homeomorph.smul g) D = D) ∧
        D ∈ supportedOn (closure (orbit G Y)) ∧ D.support = closure (orbit G Y) ∧
        SquareHomogeneous F D (2 * n ^ 2) ∧
        ∀ U ∈ 𝓝 Y, ∃ f : SchwartzBruhat X, Function.support f ⊆ U ∧ D f = 1 ∧
          ∀ E : Distribution X, OtherNilpotent Y E → E f = 0

end Langlands.Endoscopy.SplitBC
