import Langlands.Endoscopy.GenericIntertwining.MonomialSplit
import Langlands.Endoscopy.SU21.NormalizationProof

/-! # The multipliable root under restriction of scalars -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.InversionField

open MeasureTheory HarmonicAnalysis Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem

universe u

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (A : Extension K)
    (e : ReciprocityFamily K) (ε : Assignment.{u,u} K) (hε : IsSystem K e ε)
    (ψ : AdditiveCharacter K A) (μ : SelfDualMeasure K A ψ)
    (ν : ∀ k : InversionField K A, SelfDualMeasure K k.val
      (traceCharacter K A k.val k.property ψ))
    (F E : InversionField K A) (h : F.val.field ≤ E.val.field)
    (x : ArthurLine (InversionField K A))

/-- The weight-one line over the quadratic extension and the weight-two
line over the intermediate field, each induced to the ground field. -/
def unitaryGrades (κ : FieldCharacter K E.val) (ρ : FieldCharacter K F.val) : List ShahidiGrade :=
  [monomial K A e ε ψ μ E κ 1 one_pos, monomial K A e ε ψ μ F ρ 2 (by decide)]

theorem unitary_weyl (hr : x.roots = [.su F E]) :
    (x.weyl (constants K A e ε hε ψ μ ν) : ℂ) =
      SU21.weylLambda K e ε A F.val E.val F.property h ψ μ.val (ν F).val (ν E).val := by
  simp only [ArthurLine.weyl, hr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, RankOneFields.factor, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, constants_eq_tower, SU21.weylLambda, div_eq_mul_inv]

theorem unitary_conjugate_weyl (hr : x.roots = [.su F E]) :
    (x.weyl (conjugate K A e ε hε ψ μ ν) : ℂ) =
      SU21.weylLambda K e ε A F.val E.val F.property h (oppositeCharacter K A ψ)
        μ.val (ν F).val (ν E).val :=
  unitary_weyl K A e ε hε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ)
    (fun k => oppositeTraceMeasure K A k.val k.property ψ (ν k)) F E h x hr

theorem unitary_product (κ : FieldCharacter K E.val) (ρ : FieldCharacter K F.val)
    (lam : InversionField K A → ℂˣ) :
    x.shahidi lam (unitaryGrades K A e ε ψ μ F E κ ρ) 1 =
      fun s => (x.weyl lam : ℂ)⁻¹ *
        SU21.inducedProduct K e ε A F.val E.val F.property h ψ μ.val κ ρ s := by
  funext s
  simp only [ArthurLine.shahidi, unitaryGrades, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, monomial, ShahidiGrade.eval, Nat.cast_one,
    Nat.cast_ofNat, one_mul, SU21.inducedProduct]

private theorem padicCharZero (T : PadicField.{u} p) : CharZero T.Carrier :=
  Algebra.charZero_of_charZero (Padic p) T.Carrier

set_option maxHeartbeats 1000000 in
open SU21 in
/-- Formula (S1′) with the actual unitary integral and the continued
coefficient. Keeping the original Weyl factor works exactly when it
agrees with the conjugate one. -/
theorem unitary_coefficient (hr : x.roots = [.su F E]) :
    letI : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
    letI : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
    letI : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
    letI : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
    letI := (fieldData K F.val).topology
    letI := (fieldData K F.val).valuativeRel
    letI := (fieldData K F.val).localField
    letI := (fieldData K E.val).topology
    letI := (fieldData K E.val).valuativeRel
    letI := (fieldData K E.val).localField
    letI : CharZero F.val.field := padicCharZero (F.val.asPadicField (p := p))
    letI : CharZero E.val.field := padicCharZero (E.val.asPadicField (p := p))
    letI : IsModuleTopology F.val.field E.val.field :=
      PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
    letI := LocalFieldTopology.totallyDisconnectedSpace F.val.field
    letI := LocalFieldTopology.totallyDisconnectedSpace E.val.field
    letI := borel F.val.field
    letI := borel E.val.field
    letI : BorelSpace F.val.field := ⟨rfl⟩
    letI : BorelSpace E.val.field := ⟨rfl⟩
    ∀ [Algebra.IsQuadraticExtension F.val.field E.val.field]
      (dy : AdditiveHaarMeasure (TraceZero F.val.field E.val.field)),
      let ψF := traceCharacter K A F.val F.property ψ
      let ψE := traceCharacter K F.val E.val h ψF
      let dz := (ν E).val
      LineSelfDual ψF dy →
      ∀ (χ : FieldCharacter K E.val) (τ : ContinuousMonoidHom (normOne F.val.field E.val.field) ℂˣ)
        (η : FieldCharacter K F.val), (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(τ a : ℂ)‖ = 1) →
        IsNormSign E.val.field η →
        let g := unitaryGrades K A e ε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ)
          F E (inducingChar χ τ) (restrictChar F.val.field χ * η)
        let C := x.shahidi (conjugate K A e ε hε ψ μ ν) g 1
        IsLocalCoefficient ψE dz dy χ τ C ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → C s ≠ 0 ∧
          ∀ u : E.val.field, ψE.complex u ≠ 1 → ∀ c : ℂ,
            (∀ f ∈ induced s χ τ, LocalCoefficientAt c (whittaker ψE dz dy f)
              (regularWhittaker ψE dz dy u (intertwine dz dy f))) ↔ c = C s) ∧
        (IsLocalCoefficient ψE dz dy χ τ (x.shahidi (constants K A e ε hε ψ μ ν) g 1) ↔
          x.weyl (constants K A e ε hε ψ μ ν) = x.weyl (conjugate K A e ε hε ψ μ ν)) := by
  let : Algebra (Padic p) F.val.field := (F.val.asPadicField (p := p)).algebra
  let : Algebra (Padic p) E.val.field := (E.val.asPadicField (p := p)).algebra
  let : Algebra F.val.field E.val.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower (Padic p) F.val.field E.val.field := IsScalarTower.of_algebraMap_eq' rfl
  let := (fieldData K F.val).topology
  let := (fieldData K F.val).valuativeRel
  let := (fieldData K F.val).localField
  let := (fieldData K E.val).topology
  let := (fieldData K E.val).valuativeRel
  let := (fieldData K E.val).localField
  let : CharZero F.val.field := padicCharZero (F.val.asPadicField (p := p))
  let : CharZero E.val.field := padicCharZero (E.val.asPadicField (p := p))
  let : IsModuleTopology F.val.field E.val.field :=
    PadicField.padicTowerModuleTopology p (F.val.asPadicField (p := p)) (E.val.asPadicField (p := p))
  let := LocalFieldTopology.totallyDisconnectedSpace F.val.field
  let := LocalFieldTopology.totallyDisconnectedSpace E.val.field
  let := borel F.val.field
  let := borel E.val.field
  have : BorelSpace F.val.field := ⟨rfl⟩
  have : BorelSpace E.val.field := ⟨rfl⟩
  intro _ dy ψF ψE dz hdy χ τ η hχ hτ hη g C
  have hdz : SelfDualOn K E.val ψE dz := by
    unfold ψE ψF
    rw [← traceCharacter_trans]
    exact (ν E).property
  obtain ⟨hC, hform, -⟩ := normalization K e ε hε A F.val E.val F.property h
    ψ μ.val (ν F).val dy dz μ.property (ν F).property hdy hdz χ τ η hχ hτ hη
  obtain ⟨-, heq, hiff⟩ := hform (oppositeCharacter K A ψ) (Or.inr rfl)
  have hp := unitary_product K A e ε (oppositeCharacter K A ψ) (oppositeMeasure K A ψ μ)
    F E h x (inducingChar χ τ) (restrictChar F.val.field χ * η)
  have hw := unitary_conjugate_weyl K A e ε hε ψ μ ν F E h x hr
  have hc : C = coefficientFactor (fieldData K F.val) (fieldData K E.val) ψF (ν F).val dz
      η (restrictChar F.val.field χ) (inducingChar χ τ) := by
    unfold C g
    rw [hp, hw]
    exact funext heq
  rw [hc]
  refine ⟨hC, ?_, ?_⟩
  · exact coefficientStrip _ _ (fieldData K F.val) (fieldData K E.val)
      ψF (ν F).val dy dz (ν F).property hdy hdz χ τ η hχ hτ hη
  · unfold g
    rw [hp, ← Units.val_inj, hw]
    exact hiff _

end Langlands.Endoscopy.GenericIntertwining.InversionField
