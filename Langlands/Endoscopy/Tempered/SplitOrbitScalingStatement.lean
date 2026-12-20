import Langlands.Endoscopy.Tempered.SplitCentralizerExpStatement
import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.GermDilationStatement
import Langlands.Endoscopy.ActionOrbital

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
open MeasureTheory HarmonicAnalysis QuotientIntegration MulAction ActionOrbital Tempered

/-- Conjugation on the Lie algebra of the split classical group. -/
@[instance_reducible] def adjointAction (b : Family) (n : ℕ) (F : Type) [Field F] :
    MulAction (points b n F) (lieSpace b n F) where
  smul g X := ⟨g.val.val * X.val * (g.val⁻¹).val, by
    let J := gram b n F
    have adj (a : points b n F) : a.val.valᵀ * J = J * (a.val⁻¹).val := by
      have h : a.val.valᵀ * J * a.val.val = J := a.property.1
      calc
        _ = a.val.valᵀ * J * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [h]
    have hi : (g.val⁻¹).valᵀ * J = J * g.val.val := by
      have h := adj g⁻¹
      rw [Subgroup.coe_inv, inv_inv] at h
      exact h
    have hx : X.valᵀ * J = -(J * X.val) := eq_neg_of_add_eq_zero_left X.property
    change _ᵀ * J + J * _ = 0
    rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc, mul_assoc, adj,
      ← mul_assoc X.valᵀ J, hx, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, hi]
    simp only [mul_assoc, neg_add_cancel]⟩
  one_smul X := by
    apply Subtype.ext
    change (1 : Mat b n F) * X.val * ((1 : (Mat b n F)ˣ)⁻¹).val = X.val
    simp
  mul_smul g h X := by
    apply Subtype.ext
    change (g.val * h.val).val * X.val * ((g.val * h.val)⁻¹).val =
      g.val.val * (h.val.val * X.val * (h.val⁻¹).val) * (g.val⁻¹).val
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- The regular nilpotent orbital integral for a compatible quotient measure
has square homogeneity exponent `2*n^2`. -/
def SplitOrbitScalingStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (c : Fin n → F),
    (∀ i, c i ≠ 0) →
    let G := points b n F
    letI := adjointAction b n F
    ∀ (Y : lieSpace b n F), Y.val = ∑ i : Fin n, c i • negativeSimple b F i →
    let H := stabilizer G Y
    ∀ [IsModuleTopology F (lieSpace b n F)] [MeasurableSpace G] [BorelSpace G]
      [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      ∀ D : Distribution (lieSpace b n F),
      (∀ φ : SchwartzBruhat (lieSpace b n F), D φ = orbitalIntegral G Y ν φ) →
      SquareHomogeneous F D (2 * n ^ 2)

end Langlands.Endoscopy.SplitBC
