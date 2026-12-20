import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Ordinary Whittaker coefficient on a split classical group -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped NNReal
open MeasureTheory NormedSpace MulAction Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  QuotientIntegration ActionOrbital Whittaker
open Langlands.Endoscopy.Generic (indicator)

universe i v o k

/-- An orbital integral of a nilpotent lying outside the orbit of `X`. -/
def OtherNilpotent {F : Type} [Field F] [TopologicalSpace F] {b : Family} {n : ℕ}
    (X : lieSpace b n F) (D : Distribution (lieSpace b n F)) : Prop :=
  let G := points b n F
  letI := adjointAction b n F
  ∃ Z : lieSpace b n F, IsNilpotent Z.val ∧ X ∉ orbit G Z ∧
    ∃ (_ : MeasurableSpace (LeftQuotient (stabilizer G Z)))
      (ν : Measure (LeftQuotient (stabilizer G Z))),
      ∀ φ : SchwartzBruhat (lieSpace b n F), D φ = orbitalIntegral G Z ν φ

/-- An orbital integral on a distinct regular orbit, with a representative
in the negative simple directions and compatible quotient measure. -/
def OtherRegular {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {b : Family} {n : ℕ} (X : lieSpace b n F) [MeasurableSpace (points b n F)]
    (μ : Measure (points b n F)) (D : Distribution (lieSpace b n F)) : Prop :=
  let G := points b n F
  letI := adjointAction b n F
  ∃ (c : Fin n → F) (Z : lieSpace b n F), (∀ i, c i ≠ 0) ∧
    Z.val = ∑ i : Fin n, c i • negativeSimple b F i ∧ X ∉ orbit G Z ∧
    let H := stabilizer G Z
    ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : MeasurableMul H)
      (_ : MeasurableSpace (LeftQuotient H)) (_ : BorelSpace (LeftQuotient H))
      (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant)
      (ν : Measure (LeftQuotient H)), IsCompatible H μ dh ν ∧
      ∀ φ : SchwartzBruhat (lieSpace b n F), D φ = orbitalIntegral G Z ν φ

/-- Choose the group and quotient measures from the Lie algebra measure.
Every expansion with these orbit integrals has the pinned coefficient
prescribed by the Whittaker model, assuming multiplicity at most one. -/
def SplitCoefficientStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    [IsModuleTopology F (lieSpace b n F)],
    let G := points b n F
    let Y := lieSpace b n F
    let β := lieTrace b n F
    let U := unipotent b n F
    let χ := whittaker b n ψ.complex
    letI := adjointAction b n F
    ∃ (e : OpenPartialHomeomorph Y G) (X : Y) (hs : β.IsSymm) (hn : β.Nondegenerate),
      0 ∈ e.source ∧ e 0 = 1 ∧ (∀ y ∈ e.source, (e y).val.val = exp y.val) ∧
      (∃ g : G, g ∈ torus b n F ∧
        X.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) ∧
      (∀ j : ℕ, X.val ^ j = 0 ↔ size b n ≤ j) ∧
      Module.finrank F Y = n + 2 * n ^ 2 ∧
      let H := stabilizer G X
      ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
        [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y]
        [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
        [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (dY : AdditiveHaarMeasure Y),
        ∃ (a : ℝ≥0) (_ : 0 < a) (_ : (a • μ).IsHaarMeasure) (_ : (a • μ).IsMulRightInvariant)
          (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant)
          (ν : Measure (LeftQuotient H)), IsCompatible H (a • μ) dh ν ∧
          ∀ {I : Type i} (π : CharacterFamily.{0,i,v} G I) {O : Type o} [Fintype O]
            (D : CharacterGerm.{i,0,o,k} I Y O) (r₀ : O),
            D.dim = 2 * n ^ 2 →
            (∀ φ : SchwartzBruhat Y, D.regular r₀ φ = orbitalIntegral G X ν φ) →
            (∀ r, r ≠ r₀ → OtherRegular X (a • μ) (D.regular r)) →
            (∀ j, OtherNilpotent X (D.lower j)) →
            (∀ r, SquareHomogeneous F (D.regular r) D.dim) ∧
            (D.AtOne (a • μ) π e (pairingFourierSB ψ hs hn dY) →
              (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j)) →
              (∀ z, ∀ Ω ℓ : Whittaker.functionals U χ (π.rep z), Ω.val ≠ 0 → ∃ c : ℂ, ℓ = c • Ω) →
              ∀ z, D.coeff z r₀ = indicator (Nontrivial (Whittaker.functionals U χ (π.rep z))))

end Langlands.Endoscopy.SplitBC
