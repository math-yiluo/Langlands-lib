import Langlands.Endoscopy.GenericIntertwining.ComponentZeroExtension
import Langlands.Endoscopy.GenericIntertwining.ComponentWeyl
import Langlands.Endoscopy.Tempered.ZeroExtensionCompatibilityProof
import Langlands.Representation.Plancherel.CoefficientTensorPullback
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # The extended self-maps on an open subgroup and extension by zero

For a parabolic `D` of `G` contained in an open subgroup `H` and a Weyl lift `w` of `D` with
representative in `H`, the extended self-map of `w` on normalized induction from `D` and that
of the restricted lift on normalized induction from `D ∩ H` commute with extension by zero. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open Filter MeasureTheory Induction Aubert.General Tempered
open scoped _root_.Topology

universe g v

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G} {D : Parabolic G}
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The Weyl quotient of the restricted lift and that of `w`, as a measurable equivalence for
the Borel structures; it sends the class of `y` to the class of `y`. -/
def partQuotientMeasurable (hN : D.N ≤ H) (w : Lift D D) (hw : w.rep ∈ H)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hN w hw).domain] [BorelSpace (partLift hN hN w hw).domain] :
    (partLift hN hN w hw).domain ≃ᵐ w.domain :=
  (partQuotient hN hN w hw).symm.toMeasurableEquiv

@[simp] theorem partQuotientMeasurable_mk (hN : D.N ≤ H) (w : Lift D D) (hw : w.rep ∈ H)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hN w hw).domain] [BorelSpace (partLift hN hN w hw).domain]
    (y : (part hN).N) :
    partQuotientMeasurable hN w hw (Quotient.mk _ y) =
      Quotient.mk _ (subgroupOfContinuousEquiv hN y) := rfl

/-- Pushing a measure on the Weyl quotient of `w` to that of the restricted lift and back
gives the original measure. -/
theorem map_partQuotient_map (hN : D.N ≤ H) (w : Lift D D) (hw : w.rep ∈ H)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hN w hw).domain] [BorelSpace (partLift hN hN w hw).domain]
    (μ : Measure w.domain) :
    (μ.map (partQuotient hN hN w hw)).map (partQuotientMeasurable hN w hw) = μ := by
  rw [Measure.map_map (partQuotientMeasurable hN w hw).measurable
    (partQuotient hN hN w hw).continuous.measurable]
  have h : (partQuotientMeasurable hN w hw ∘ partQuotient hN hN w hw) = id :=
    funext fun x => (partQuotient hN hN w hw).symm_apply_apply x
  rw [h, Measure.map_id]

variable [NonarchimedeanGroup G] [NonarchimedeanGroup H]

/-- The extension on the inducing space of the restricted lift: the same linear map as `A`. -/
def partExtension (hN : D.N ≤ H) (w : Lift D D) (hw : w.rep ∈ H) {π : Representation ℂ D.M V}
    (A : (w.act π).Equiv π) :
    ((partLift hN hN w hw).act (leviPart hN π)).Equiv (leviPart hN π) :=
  Representation.Equiv.mk A.toLinearEquiv
    (fun m => A.isIntertwining' (H.subtype.subgroupComap D.M m))

@[simp] theorem partExtension_apply (hN : D.N ≤ H) (w : Lift D D) (hw : w.rep ∈ H)
    {π : Representation ℂ D.M V} (A : (w.act π).Equiv π) (x : V) :
    partExtension hN w hw A x = A x := rfl

variable [LocallyCompactSpace G] [LocallyCompactSpace H]

/-- The extended self-map of `w` on normalized induction from `D` and that of the restricted
lift on normalized induction from `D ∩ H`, with the same extension `A` on the inducing space,
commute with extension by zero, provided the operators on both sides are the values at `0` of
Weyl lines (`WeylLine`) whose measures correspond under the identification of Weyl quotients. -/
theorem zeroExtension_selfMap (ho : IsOpen (H : Set G)) (hP : D.P ≤ H)
    (w : Lift D D) (hw : w.rep ∈ H)
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift (radical_le hP) (radical_le hP) w hw).domain]
    [BorelSpace (partLift (radical_le hP) (radical_le hP) w hw).domain]
    (μ : Measure w.domain) (π : ℂ → Representation ℂ D.M V)
    (R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (w.act (π z))))
    (T : ∀ z, ((part (radical_le hP)).ind (leviPart (radical_le hP) (π z))).IntertwiningMap
      ((part (radical_le hP)).ind
        ((partLift (radical_le hP) (radical_le hP) w hw).act (leviPart (radical_le hP) (π z)))))
    (K : Subgroup G) (L : Subgroup H) (s : ℂ) (S : Set ℂ) (r : ℂ → ℂ)
    (hS : IsPreconnected S) (hs : s ∈ S) (h0 : (0 : ℂ) ∈ S) (hr : ∀ᶠ z in 𝓝[≠] s, r z ≠ 0)
    (hR : WeylLine w μ π R K s S r)
    (hT : WeylLine (partLift (radical_le hP) (radical_le hP) w hw)
      (μ.map (partQuotient (radical_le hP) (radical_le hP) w hw))
      (fun z => leviPart (radical_le hP) (π z)) T L s S r)
    (hπ : IsSmooth (π 0))
    (hB : ∀ C : OpenSubgroup (part (radical_le hP)).M,
      ∃ C' : OpenSubgroup (part (radical_le hP)).M, IsCompact (C' : Set (part (radical_le hP)).M) ∧
        C' ≤ C)
    (hKL : K.subgroupOf H ≤ L)
    (hF : ∀ a₀ : (part (radical_le hP)).sections (leviPart (radical_le hP) (π 0)),
      ∃ a : ∀ z, (part (radical_le hP)).sections (leviPart (radical_le hP) (π z)),
        a 0 = a₀ ∧ Flat (part (radical_le hP)) L (fun z => leviPart (radical_le hP) (π z)) a)
    (A : (w.act (π 0)).Equiv (π 0)) :
    (w.selfMap (π 0) (R 0) A).toLinearMap ∘ₗ (zeroExtension ho hP (π 0)).toLinearMap =
      (zeroExtension ho hP (π 0)).toLinearMap ∘ₗ
        ((partLift (radical_le hP) (radical_le hP) w hw).selfMap (leviPart (radical_le hP) (π 0))
          (T 0) (partExtension (radical_le hP) w hw A)).toLinearMap := by
  have hM : D.M ≤ H := D.split.levi_le.trans hP
  have hσ : IsSmooth (leviPart (radical_le hP) (π 0)) :=
    Langlands.isSmooth_comp _ (subgroupOfContinuousEquiv hM).continuous hπ
  have hd : ∀ ℓ : SmoothDual (leviPart (radical_le hP) (π 0)),
      ℓ.val.comp (LinearEquiv.refl ℂ V).toLinearMap ∈ smoothVectors (π 0).dual := by
    intro ℓ
    have h := ℓ.property
    change ℓ.val ∈ smoothVectors
      (Representation.dual ((π 0).comp (subgroupOfContinuousEquiv hM).toMonoidHom)) at h
    rw [Plancherel.smoothVectors_dual_comp_continuousMulEquiv] at h
    exact h
  exact Tempered.zeroExtensionCompatibility H D (part (radical_le hP)) w
    (partLift (radical_le hP) (radical_le hP) w hw)
    (subgroupOfContinuousEquiv (radical_le hP)).toMulEquiv ho hP rfl (fun _ => rfl) μ _
    (partQuotientMeasurable (radical_le hP) w hw) (map_partQuotient_map (radical_le hP) w hw μ)
    (fun _ => rfl) π (fun z => leviPart (radical_le hP) (π z)) R T K L s S r hS hs h0 hr hR hT
    hσ hB hKL hF (LinearEquiv.refl ℂ V) (fun z => zeroExtension ho hP (π z)) hd
    (fun z a h => zeroExtension_eval_mem ho hP (π z) a h)
    (fun z a x hx => zeroExtension_eval_not_mem ho hP (π z) a hx) A
    (partExtension (radical_le hP) w hw A) (fun _ => rfl)

end Langlands.Endoscopy.GenericIntertwining.Component
