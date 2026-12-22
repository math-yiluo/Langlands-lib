import Langlands.Endoscopy.CoTempered.LiteralInverse
import Langlands.Endoscopy.CoTempered.RadicalMeasureProof
import Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactorsProof
import Langlands.Endoscopy.GenericIntertwining.NormalizedInverseOnProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory ReflectionAdjoint HarmonicAnalysis
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open scoped ComplexConjugate

universe u g v

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D)

namespace LiteralInverse
section
variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
  [BorelSpace (WeylQuotient D.N w.pullback.N 1)]

omit [LocallyCompactSpace G] in
theorem same_preserves (ρ : Measure w.domain) :
    MeasurePreserving w.transports_pullback.quotient (sameMeasure w ρ) ρ := by
  let e := w.transports_pullback.quotient
  refine ⟨e.continuous.measurable, ?_⟩
  change (ρ.map e.symm).map e = ρ
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    Homeomorph.self_comp_symm, Measure.map_id]

end

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)
  (B C : ArthurBlock F) (I I' : InversionFields ψ) (ζ : ℂˣ)

private theorem epsilon_cancel (a b : BaseGrade F) (h : OppositeGrade μ a b) (z : ℂ) :
    gradeEpsilon μ a (1 / 2 + z) * gradeEpsilon μ b (1 / 2 + -z) =
      gradeEpsilon μ a (1 / 2) * gradeEpsilon μ b (1 / 2) := by
  obtain ⟨c, ha, hb⟩ := h.slope
  rw [ha z, hb (-z), mul_mul_mul_comm, ← Complex.exp_add, mul_neg, add_neg_cancel,
    Complex.exp_zero, mul_one]

private theorem left_eq (A : ArthurBlock F) (J : InversionFields ψ) (s : ℂ) :
    A.left μ J s = (weylLambda μ J : ℂ)⁻¹ *
      (gradeEpsilon μ A.mixed (1 / 2 + s) * gradeEpsilon μ A.pureGrade (1 / 2 + 2 * s)) := rfl

theorem left_inverse (h : B.Opposite μ C)
    (h₀ : (ζ : ℂ) * C.left μ I' 0 * B.left μ I 0 = 1) (s : ℂ) :
    B.left μ I s * ((ζ : ℂ) * C.left μ I' (-s)) = 1 := by
  rw [← h₀, mul_comm ((ζ : ℂ) * _), mul_left_comm (B.left μ I s),
    mul_left_comm (B.left μ I 0)]
  simp only [left_eq, mul_neg, mul_zero, add_zero]
  congr 1
  rw [mul_mul_mul_comm, mul_mul_mul_comm (gradeEpsilon μ B.mixed _),
    epsilon_cancel μ _ _ h.1, epsilon_cancel μ _ _ h.2]
  ring

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1200000 in
theorem left_laws (π : Representation ℂ D.M V) (h : B.Opposite μ C)
    (h₀ : (ζ : ℂ) * C.left μ I' 0 * B.left μ I 0 = 1) (s : ℂ) :
    let a := B.left μ I s
    let b := (ζ : ℂ) * C.left μ I' (-s)
    (forthBack w).LeftCocycle (forthBack w).transports_pullback
      (back w).transports_pullback (unitLift D).transports_pullback π a b 1 ∧
    (backForth w).LeftCocycle (backForth w).transports_pullback
      w.transports_pullback (unitLift D).transports_pullback (w.act π) b a 1 := by
  have e := left_inverse μ B C I I' ζ h h₀ s
  dsimp only
  constructor
  · apply (forthBack w).leftCocycle_of_scalar π _ _ _ (one_ne_zero : (1 : ℕ) ≠ 0)
    · simp [forthBack]
    · intro x
      simp [e, forthBack]
  · apply (backForth w).leftCocycle_of_scalar (w.act π) _ _ _ (one_ne_zero : (1 : ℕ) ≠ 0)
    · simp [backForth]
    · intro x
      rw [mul_comm, e]
      simp [backForth]

end

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)

theorem correction_product (B C : ArthurBlock F) (I I' : InversionFields ψ) :
    (reverseCorrection μ B C I I' : ℂ) * C.left μ I' 0 * B.left μ I 0 = 1 := by
  have hu (X : ArthurBlock F) (J : InversionFields ψ) : (leftUnit μ X J : ℂ) = X.left μ J 0 := by
    rw [leftUnit, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  rw [← hu, ← hu, reverseCorrection, mul_assoc, ← Units.val_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one]

theorem literalScalars {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {D : Parabolic G}
    (w : Lift D D) (U : Set ℂ)
    (blocks : LeviParabolic D.M → LeviParabolic D.M → ArthurBlock F)
    (fields : G → InversionFields ψ) :
    let B := blocks D.toLevi w.pullback
    let C := blocks w.pullback D.toLevi
    let I := fields w.rep
    let I' := fields w.rep⁻¹
    let ζ := reverseCorrection μ B C I I'
    B.Opposite μ C → ‖B.left μ I 0‖ = 1 →
    AdjointScalars.{u,g} w (fun s => (B.multiplier μ I s)⁻¹)
      (fun t => ((ζ : ℂ) * C.multiplier μ I' (-t))⁻¹) (fun _ => 1) U := by
  intro B C I I' ζ hop hn
  refine ⟨p, inferInstance, F, ψ, μ, blocks, fields, ζ, hop, hn,
    correction_product μ B C I I', fun s _ => ?_, fun t _ => ?_⟩
  · exact (one_mul _).trans (inv_inv _)
  · exact inv_inv _

end

section
variable {P M N : Subgroup G} {O : OuterParabolic P M N} (R : Reflection O)
  [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace (WeylQuotient N N R.w⁻¹)] [BorelSpace (WeylQuotient N N R.w⁻¹)]

theorem back_preserves (dn : Measure N) :
    MeasurePreserving (fun n : N => (Quotient.mk _ n : reverseDomain R.onOuter))
      dn (backMeasure R dn) := by
  have h : Continuous (fun n : N => (Quotient.mk _ n : reverseDomain R.onOuter)) :=
    continuous_quotient_mk'
  exact ⟨h.measurable, rfl⟩

omit [BorelSpace N] in
theorem same_both [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace (WeylQuotient N R.onOuter.pullback.N 1)]
    [BorelSpace (WeylQuotient N R.onOuter.pullback.N 1)]
    [MeasurableSpace (WeylQuotient N (back R.onOuter).pullback.N 1)]
    [BorelSpace (WeylQuotient N (back R.onOuter).pullback.N 1)] (dn : Measure N) :
    MeasurePreserving R.onOuter.transports_pullback.quotient
      (sameMeasure R.onOuter (R.maximalMeasure dn)) (R.maximalMeasure dn) ∧
    MeasurePreserving (back R.onOuter).transports_pullback.quotient
      (sameMeasure (back R.onOuter) (backMeasure R dn)) (backMeasure R dn) :=
  ⟨same_preserves R.onOuter _, same_preserves (back R.onOuter) _⟩

set_option maxHeartbeats 1800000 in
theorem geometry [MeasurableSpace M] [MeasurableSpace R.maximalDomain]
    [BorelSpace R.maximalDomain] [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    {F : Type u} [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (dx : AdditiveHaarMeasure F) {d e : ℕ} (C : RadicalChart F N d e)
    (K : OpenSubgroup G) (hk : IsCompact (K : Set G))
    (hi : ∀ x : G, ∃ (p : P) (k : K), x = p.val * k.val) (hp : IsClosed (P : Set G))
    (dm : Measure M) (hr : dm.IsMulRightInvariant)
    (hm : MeasurePreserving R.onOuter.levi dm dm)
    (hδ : ∀ m : M, conj ((Reflection.outer O).half.toMonoidHom
          (Subgroup.inclusion O.split.levi_le m) : ℂ) *
        ((Reflection.outer O).half.toMonoidHom
          (Subgroup.inclusion O.split.levi_le (R.onOuter.levi m)) : ℂ) = 1) :
    (C.volume dx).IsHaarMeasure ∧ (C.volume dx).IsMulRightInvariant ∧
    Geometry K.toSubgroup R.onOuter dm (C.volume dx)
      (R.maximalMeasure (C.volume dx)) (backMeasure R (C.volume dx)) := by
  have h := radicalMeasure.{u,g,0,0} dx R C
  exact ⟨h.1, h.2.1, hk, K.isOpen, hi, hp, O.continuous, O.unimodular, hδ, hr, hm,
    (radicalCoordinates.{g,0,0} R (C.volume dx)).2.1, back_preserves R _⟩

end
end LiteralInverse

open LiteralInverse

theorem literalInverse : LiteralInverseStatement.{u,g,v} := by
  refine ⟨@same_preserves, @geometry, @left_laws, ?_⟩
  intro G _ _ _ _ D w p _ F ψ μ U blocks fields
  exact literalScalars μ w U blocks fields

end Langlands.Endoscopy.CoTempered.MainDiagram
