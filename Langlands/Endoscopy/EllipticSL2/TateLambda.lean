import Langlands.Endoscopy.EllipticSL2.Factors
import Langlands.Endoscopy.SU21.NormSignProof

/-! # The quadratic λ-factor from the Tate epsilon value -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

section Character

variable {K : Type} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (d : K) [Fact (¬ IsSquare d)]

theorem existsUnique_normCharacter : ∃! κ : Quasicharacter K, SU21.IsNormSign (Extension d) κ := by
  have : Algebra.IsQuadraticExtension K (Extension d) :=
    { finrank_eq_two' := by apply QuadraticAlgebra.finrank_eq_two }
  exact SU21.existsUnique_isNormSign K (Extension d)

/-- The continuous quadratic character whose kernel is the norm group. -/
def normCharacter : Quasicharacter K := (existsUnique_normCharacter d).choose

theorem normCharacter_spec : SU21.IsNormSign (Extension d) (normCharacter d) :=
  (existsUnique_normCharacter d).choose_spec.1

theorem normCharacter_apply (a : Kˣ) : (normCharacter d a : ℂ) = normWeight d (a : K) := by
  rw [normWeight_unit, normSign]
  have h := normCharacter_spec d
  split
  · rename_i ha
    rw [(h.2.2 a).mpr ha, Units.val_one]
  · rename_i ha
    rw [SU21.eq_neg_one_of_sq_eq_one (h.2.1 a) (mt (h.2.2 a).mp ha), Units.val_neg, Units.val_one]

end Character

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData)
  (d : F.Carrier) [Fact (¬ IsSquare d)]

local notation "Additive" => @UnitaryAdditiveCharacter F.Carrier _ T.topology
local notation "Haar" => @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)

/-- The λ-factor for the quadratic field `F(√d)` in the central Tate normalization. -/
def tateLambda (ψ : Additive) (dx : Haar) : ℂ :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  SU21.quadraticLambda T (normCharacter d) ψ dx

theorem tateLambda_spec (ψ : Additive) (dx : Haar) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx → tateLambda T d ψ dx ≠ 0 ∧
      tateLambda T d ψ dx ^ 2 = normWeight d (-1) ∧
      tateLambda T d (ψ.scale (-1)) dx = normWeight d (-1) * tateLambda T d ψ dx := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  intro hsd
  have h := SU21.quadraticLambda_spec T (normCharacter d) (normCharacter_spec d).2.1 ψ dx hsd
  rw [normCharacter_apply, Units.val_neg, Units.val_one] at h
  exact h

theorem tateLambda_scale (ψ : Additive) (dx : Haar) (a : F.Carrierˣ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    tateLambda T d (ψ.scale a) (TateRecovery.scaledHaar T dx a) =
      normWeight d (a : F.Carrier) * tateLambda T d ψ dx := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have h := TateRecovery.epsilon_scale T (normCharacter d) ψ dx a (1 / 2)
  rw [sub_self, TateRecovery.absPower, zero_mul, Complex.exp_zero, mul_one, normCharacter_apply] at h
  exact h

end Langlands.Endoscopy.EllipticSL2
