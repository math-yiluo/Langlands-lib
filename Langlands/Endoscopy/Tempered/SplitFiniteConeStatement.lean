import Langlands.Endoscopy.Tempered.SplitCoefficientStatement
import Langlands.Endoscopy.Tempered.OrbitalLimitStatement
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.LocalField.Definitions

/-! # A finite nilpotent cone for the split local character expansion -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital Tempered HarmonicAnalysis
universe i

/-- Nilpotent elements whose index falls short of the defining dimension. -/
def LowerNilpotent {b : Family} {n : ℕ} {F : Type} [Field F] (Z : lieSpace b n F) : Prop :=
  0 < size b n ∧ Z.val ^ (size b n - 1) = 0

/-- Construct the orbital distributions of the germ from finiteness of the
lower orbit set and existence of convergent lower quotient integrals. The
distinguished orbital integral has its supplied normalization. -/
def SplitFiniteConeStatement : Prop :=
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
      (Set.range (fun z : {z : Y // LowerNilpotent z} => orbit G z.val)).Finite →
      (∀ z : Y, LowerNilpotent z → ∃ D : Distribution Y, Generic.QuotientOrbital dg z D) →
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
