import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConePair

/-! # Integral pairs for changes of label within one chamber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.ConePair

open Langlands.RealReductive Langlands.Archimedean Wall
open _root_.MeasureTheory Filter Set
open scoped _root_.Topology NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}

section

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

private theorem translated [IsProbabilityMeasure μ] (h : w.Carries) (hk : w.rep ∈ R.maximalCompact)
    (hτ : w.act σ = τ) (hq : ∀ z, w.parameter (p z) = q z) :
    w.ConeIntegral μ (fun z => identify hτ (hq z) (w.left σ (p z) h)) ∧
    CompactCurve (p 0) (q 0) (fun z => identify hτ (hq z) (w.left σ (p z) h)) := by
  have he : (fun z => w.parameter (p z)) = q := funext hq
  subst τ q
  change w.ConeIntegral μ (fun z => w.left σ (p z) h) ∧
    CompactCurve (p 0) (w.parameter (p 0)) (fun z => w.left σ (p z) h)
  refine ⟨⟨rfl, fun _ => rfl, 0, fun z _ => w.realizes_left σ (p z) μ h⟩, ?_⟩
  have test (F : P.normalizedInductionSmooth σ (p 0))
      (L : Q.normalizedInductionSpace (w.act σ) (w.parameter (p 0)) →L[ℂ] ℂ) :
      pictureCoefficient (p 0) (w.parameter (p 0)) (fun z => w.left σ (p z) h) F L =
        fun _ => L (Q.normalizedInductionEmbed (w.act σ) (w.parameter (p 0)) (w.left σ (p 0) h F)) :=
    funext fun z => by rw [pictureCoefficient, w.inPicture_left σ (p z) (p 0) h hk]
  constructor
  · intro F _ L
    rw [test]
    exact fun _ _ => analyticAt_const.meromorphicAt
  · intro t
    exact Eventually.of_forall fun z F _ L => by rw [test]; exact continuousAt_const

variable [MeasurableSpace w.inverseLift.domain] {η : Measure w.inverseLift.domain}

/-- Retain the pair after identifying its target coefficient and parameter. -/
def retarget {f : ℂ → ℂ}
    (C : w.ConePair μ η σ (w.act σ) p (fun z => w.parameter (p z)) f)
    (hτ : w.act σ = τ) (hq : ∀ z, w.parameter (p z) = q z) : w.ConePair μ η σ τ p q f := by
  have he : (fun z => w.parameter (p z)) = q := funext hq
  subst τ q
  exact C

/-- Translation by a compact representative and its inverse, in mass one. -/
def translation [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (h : w.Carries)
    (h' : w.inverseLift.Carries) (hk : w.rep ∈ R.maximalCompact) :
    w.ConePair μ η σ (w.act σ) p (fun z => w.parameter (p z)) 1 := by
  have ha := translated (σ := σ) (p := p) (μ := μ) h hk rfl (fun _ => rfl)
  have hb := translated (μ := η) (p := fun z => w.parameter (p z)) h'
    (R.maximalCompact.inv_mem hk) (w.inverse_act σ) (fun z => w.inverse_parameter (p z))
  refine ⟨fun z => w.left σ (p z) h, fun z => w.returning (w.inverseLift.left (w.act σ)
    (w.parameter (p z)) h'), ha.1, hb.1, ha.2, hb.2, fun _ => Eventually.of_forall fun z => ?_⟩
  let A := w.left σ (p z) h
  let B := w.inverseLift.left (w.act σ) (w.parameter (p z)) h'
  change ProductScalar A.toLinearMap (w.returning B).toLinearMap (1 : ℂ)⁻¹
  rw [inv_one]
  constructor
  · intro F
    rw [one_smul]
    apply Subtype.ext
    change (w.returning B (A F)).val = F.val
    rw [returning_apply]
    funext g
    change F.val (g * w.rep⁻¹ * w.rep) = F.val g
    rw [inv_mul_cancel_right]
  · intro F
    rw [one_smul]
    apply Subtype.ext
    funext g
    change (w.returning B F).val (g * w.rep) = F.val g
    rw [returning_apply]
    change F.val (g * w.rep * w.rep⁻¹) = F.val g
    rw [mul_inv_cancel_right]

end

private theorem carry_ratio (M : RootBases S) {k : ℝ≥0} (hk : k ≠ 0)
    (a : WeylLift S P) (b : WeylLift S Q) (hw : w = a.ratio b)
    [MeasurableSpace w.domain] [BorelSpace w.domain] (he : (a.ratio b).inversions = ∅) :
    w.Carries ∧ IsProbabilityMeasure (M.rootVolume k b w) := by
  subst w
  rw [RootBases.rootVolume_ratio]
  have hp := M.probability k a b he
  exact ⟨carries_of_empty _ (M.measureLaw k a b hk) (a.ratio b).hasOppositeRepresentatives he, hp⟩

open CompactLabel

def same (M : RootBases S) {k : ℝ≥0} (hk : k ≠ 0)
    (δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) (r : ℂ → S.ComplexDual)
    (i j : CompactLabel S) (h : (labeling S).pos i = (labeling S).pos j)
    [MeasurableSpace (i.lift.ratio j.lift).domain] [BorelSpace (i.lift.ratio j.lift).domain]
    [MeasurableSpace (i.lift.ratio j.lift).inverseLift.domain]
    [BorelSpace (i.lift.ratio j.lift).inverseLift.domain] :
    let a := i.lift.ratio j.lift
    a.ConePair (M.rootVolume k j.lift a) (M.rootVolume k i.lift a.inverseLift)
      (i.lift.act δ) (j.lift.act δ) (fun z => i.lift.parameter (r z)) (fun z => j.lift.parameter (r z)) 1 := by
  obtain ⟨ha, pa⟩ := carry_ratio M hk i.lift j.lift rfl (empty_of_same h)
  obtain ⟨hb, pb⟩ := carry_ratio M hk j.lift i.lift (i.lift.ratio_inverse j.lift) (empty_of_same h.symm)
  exact (translation ha hb (ratio_compact i j)).retarget (i.lift.ratio_act j.lift δ)
    (fun z => i.lift.ratio_parameter j.lift (r z))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.ConePair
