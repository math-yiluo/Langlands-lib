import Langlands.Endoscopy.Tempered.SplitCoefficientStatement
import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.LocalField.Definitions

/-! # A finite family of principal orbital integrals with a prescribed first term -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital Tempered
  HarmonicAnalysis HarmonicAnalysis.Distribution

/-- Complete a given pinned orbital integral to a finite family on all
rational orbits of maximal index, with tests isolating individual terms. -/
def SplitPrincipalFamilyStatement : Prop :=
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
      ∃ (_ : ContinuousSMul G Y) (O : Type) (_ : Fintype O) (r₀ : O) (A : O → OrbitTerm dg Y),
        (A r₀).x = X ∧ (∀ f : SchwartzBruhat Y, (A r₀).integral f = orbitalIntegral G X ν f) ∧
        (∀ Z : Y, (∀ k : ℕ, Z.val ^ k = 0 ↔ size b n ≤ k) ↔ ∃! i, Z ∈ orbit G (A i).x) ∧
        (∀ i j, i ≠ j → OtherRegular (A i).x dg (A j).integral) ∧
        ∀ i, (A i).weight = 1 ∧ (∀ k : ℕ, (A i).x.val ^ k = 0 ↔ size b n ≤ k) ∧
          (∀ g : G, pushforward (Homeomorph.smul g) (A i).integral = (A i).integral) ∧
          (A i).integral.support = closure (orbit G (A i).x) ∧
          SquareHomogeneous F (A i).integral (2 * n ^ 2) ∧
          ∀ U ∈ 𝓝 (A i).x, ∃ f : SchwartzBruhat Y, Function.support f ⊆ U ∧
            (A i).integral f = 1 ∧ ∀ E : Distribution Y, OtherNilpotent (A i).x E → E f = 0

end Langlands.Endoscopy.SplitBC
