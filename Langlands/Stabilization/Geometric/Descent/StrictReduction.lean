import Langlands.Stabilization.Geometric.Descent.ExceptionalPeriod
import Langlands.Stabilization.Geometric.Descent.CharacterReduction
import Langlands.Stabilization.Geometric.Descent.SingleRational

/-! # Strict induction for noncentral rational descent and central projection -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange CentralPeriod TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {X Y : Set (EllipticCase.{0,0,0,0} F)}

theorem InductionHypothesis.strict_extension (ih : InductionHypothesis G X)
    (l : GlobalCentralExtension H G)
    (hdim : ∀ i, (H.component i).derivedDimension = (G.component (l.index i)).derivedDimension)
    (hsmall : ∀ e ∈ Y, StrictlySmaller e.group H → e ∈ X) :
    InductionHypothesis H (strictCases H Y) := by
  rintro e ⟨he, hs⟩ _
  apply ih e (hsmall e he hs)
  left
  intro i j
  obtain ⟨k, rfl⟩ := l.bijective.surjective j
  rw [← hdim]
  exact hs i k

private theorem strict_kernel {B : CoefficientCase.{0,0,0,0} F}
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases)))
    (hm : B ∈ W.cases) (hs : StrictlySmaller B.G G)
    (hk : ∃ (R : GlobalKGroup F) (p : GlobalCentralExtension B.G R), B.Z = p.globalKernel) :
    B.C.EllipticComparison := by
  rcases B with ⟨H, Z, χ, S, T, D, C⟩
  change ∃ (R : GlobalKGroup F) (p : GlobalCentralExtension H R), Z = p.globalKernel at hk
  obtain ⟨R, p, hp⟩ := hk
  subst Z
  exact ih ⟨H, R, p, χ, S, T, D, C⟩ ⟨hm, hs⟩ (Or.inl hs)

variable {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {ζ : q.globalKernel.Character} {U : GeometricTests ζ S} {E : DistributionBasis ζ S U}

/-- On a noncentral fibre every contributing descendant is strictly smaller. -/
theorem MeasuredSystem.noncentral_strict_iff {a : E.Γ}
    {C : CoefficientFamilies.{0,0,0,0} E}
    (L : MeasuredSystem W C a rationalComponentRatio unipotentBounded)
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases)))
    (hdim : DescendantDimensionStatement.{0}) (ha : E.admissibleΓ a) (hn : ¬ CentralΓ q E a) :
    L.sum.EndoscopicDescent C ↔ C.aEndEll a = C.aEll a := by
  have he : L.sum.endoscopicInner = L.sum.inner := by
    apply L.sum.endoscopicInner_eq_inner
    intro d h
    obtain ⟨R, p, hp, _⟩ := (L.measured d h).some.projection
    have hs := hdim rationalComponentRatio F G Q (L.slice d h).H q (L.rep d h).i
      (L.rep d h).s (L.slice d h).l (L.slice d h).E
      (fun hc => hn ((L.rep d h).central_iff.mpr fun _ => hc))
    have hc := strict_kernel (B := (L.slice d h).data.term.problem) ih (L.slice d h).mem hs
      ⟨R, p, hp⟩
    exact (L.sum.term d h).C.eqOn_unipotent coefficientRecursion (L.slice d h).elliptic
      (fun x hx _ hadm => hc.1 x hx hadm)
  obtain ⟨hf, hd⟩ := L.descent unipotentOutside rationalUnipotentRatio
    unipotentCentralProjection unipotentClass invariantDescent ha
  unfold InvariantSum.EndoscopicDescent InvariantSum.endoscopicValue
  rw [he, and_iff_right hf, hd]
  rfl

namespace CharacterReduction

variable {P : CentralPeriod ζ S} {m : P.Volume} {v : LiftVolume m}
    {T : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S T}
    (R : CharacterReduction M v D E)

/-- Analytic and coverage conditions for projection with only strict induction. -/
structure ProjectionData (b : ∀ t, M.Lower t) (X : Set (EllipticCase.{0,0,0,0} F)) : Prop where
  covered : R.aux.Covered b X
  cuts : R.aux.ExceptionalCuts
  invariant : R.aux.InvariantPeriods m b
  varies : VariesAway q E (liftable v D E)

variable {R} {b : ∀ t, M.Lower t}

theorem ProjectionData.reduce (p : R.ProjectionData b X) (hM : M.Inputs)
    (hb : M.IsSolution b) (ih : InductionHypothesis G (strictCases G X))
    (hn : NoncentralComparison (globalExtension G) (R.plain b)) :
    NoncentralComparison q (R.fixed b) := by
  have hs := (((coefficientInduction M).2 hM).2 b hb).1
  apply p.varies.extract (R.fixed b) R.weyl ((hs ⟨_, R.tgt⟩).2 elliptic).1 R.span
  rintro g ⟨hg, f, hp, hf, ht, ha, hnull⟩
  have pair := R.root f g hp hg hf ht
  have hw := (R.aux.weyl _ _ _ _ pair).1
  have hi := hs ⟨_, R.src⟩
  have he (z) := hn.forms hw hi.1 (hi.2 elliptic).1 _ (hf z) (ha z)
  have hproper := PeriodTransfers.proper_of_cuts hM hb ih p.covered p.cuts p.invariant _ _ _ _ pair
  constructor
  · by_cases h : G.toMultipleGroup.IsQuasiSplit
    · rw [CoefficientFamilies.endoscopicForm, ite_eq_left h]
    rw [CoefficientFamilies.endoscopicForm, ite_eq_right h]
    apply hproper.unique (p.invariant _ _ _ _ pair)
    intro z
    have ht := (he z).1
    rw [CoefficientFamilies.endoscopicForm, ite_eq_right h] at ht
    exact congrArg (· * weight (ζ := ζ) z) ht
  · intro h hg'
    have hS := R.aux.residual_of_proper pair p.invariant hproper h h
    have hzero : m.Integrates (fun _ => 0) 0 :=
      ⟨fun _ => 0, fun _ => rfl, integrable_zero _ _ _, integral_zero _ _⟩
    exact hS.unique hzero (fun z =>
      mul_eq_zero_of_left ((he z).2 h (hnull h hg' z)) _)

end CharacterReduction
end Langlands.Stabilization.Geometric.Descent
