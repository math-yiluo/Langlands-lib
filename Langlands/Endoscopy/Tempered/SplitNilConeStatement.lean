import Langlands.Endoscopy.Tempered.SplitFiniteConeStatement

/-! # A complete finite family of split nilpotent orbital distributions -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital Tempered HarmonicAnalysis
universe i

/-- A cone on all nilpotent orbits with the prescribed principal integral and
homogeneous lower distributions. -/
def SplitNilConeStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := t2Space_of_finiteDimensional F F
    ∀ (b : Family) (n : ℕ),
    let G := points b n F
    let Y := lieSpace b n F
    letI := adjointAction b n F
    ∀ (X : Y), (∃ g : G, g ∈ torus b n F ∧
      X.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) →
    let H := stabilizer G X
    ∀ [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      ∀ (I : Type i), ∃ (_ : ContinuousSMul G Y) (O : Type) (_ : Fintype O) (r₀ : O)
          (D : CharacterGerm.{i,0,0,0} I Y O),
        D.dim = 2 * n ^ 2 ∧
        (∀ φ : SchwartzBruhat Y, D.regular r₀ φ = orbitalIntegral G X ν φ) ∧
        (∀ r, r ≠ r₀ → OtherRegular X dg (D.regular r)) ∧
        (∀ j, OtherNilpotent X (D.lower j)) ∧
        (∀ r, SquareHomogeneous F (D.regular r) D.dim) ∧
        (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) ∧
        D.FiniteCone G {z : Y | IsNilpotent z.val}

end Langlands.Endoscopy.SplitBC
