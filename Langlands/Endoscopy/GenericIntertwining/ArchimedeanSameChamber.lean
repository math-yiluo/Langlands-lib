import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRatioIntegral

/-! # Smooth integrals with no root inversions -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open _root_.MeasureTheory Set Filter
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} (w : WeylLift P Q)

/-- With no inversions, contraction at zero forces the chosen opposite
representative of each quotient class to be the identity. -/
theorem class_eq_one (hw : w.HasOppositeRepresentatives) (hi : w.inversions = ∅)
    (z : w.domain) : z = Quotient.mk _ (1 : radical Q) := by
  let := R.t2Space
  obtain ⟨u, rfl, hu⟩ := hw z
  have ht := w.contracts_of_inversions 0 (by simp [hi]) u ⟨_, hu⟩ rfl
  have he : w.rep⁻¹ * (u : G)⁻¹ * w.rep = 1 := by
    have hf (g : G) : P.splitFlow 0 g = fun _ => g := by
      funext t
      simp [ParabolicPair.splitFlow, P.splitPartExp_zero]
    rw [hf] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hu' : u = 1 := by
    have e := congrArg (fun g => w.rep * g * w.rep⁻¹) he
    simp [← mul_assoc] at e
    exact e
  rw [hu']

theorem carries_of_empty [MeasurableSpace w.domain] {μ : Measure w.domain}
    [IsProbabilityMeasure μ] (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (hi : w.inversions = ∅) : w.Carries := by
  constructor
  · intro n
    have he := QuotientGroup.rightRel_apply.mp (Quotient.exact (w.class_eq_one hw hi
      (Quotient.mk _ n)).symm)
    change w.rep⁻¹ * ((n : G) * (1 : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P at he
    simpa only [inv_one, mul_one, inv_inv] using he
  · intro X
    obtain ⟨φ, hφ, -, hm⟩ := hμ.conj 1 X
    have he := congrArg (fun η : Measure w.domain => η univ) hm
    simp only [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ,
      Measure.smul_apply, smul_eq_mul, mul_one] at he
    have hr := congrArg ENNReal.toReal he.symm
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one,
      Real.exp_eq_one_iff, sub_eq_zero] at hr
    exact hr

namespace CompactLabel

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {i j : CompactLabel S}

theorem empty_of_same (h : (labeling S).pos i = (labeling S).pos j) :
    (i.lift.ratio j.lift).inversions = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro α hα
  have hr := i.lift.isRoot_split hα.1.1
  have hp : S.rootRay (i.lift.split.symm.dualMap α) ∈ i.lift.positiveDirections := by
    apply (i.lift.mem_positiveDirections hr).mpr
    change 0 < α (i.lift.split.symm (i.lift.split i.pair.regularElement))
    rw [i.lift.split.symm_apply_apply]
    exact hα.1.2
  change i.lift.positiveDirections = j.lift.positiveDirections at h
  rw [h] at hp
  exact hα.2.not_gt ((j.lift.mem_positiveDirections hr).mp hp)

theorem ratio_compact (i j : CompactLabel S) : (i.lift.ratio j.lift).rep ∈ R.maximalCompact :=
  R.maximalCompact.mul_mem j.compact (R.maximalCompact.inv_mem i.compact)

namespace RatioIntegral

/-- The mass and multiplier conventions on a one-point integration space. -/
structure Trivial (D : RatioIntegral σ i j) : Prop where
  probability : let _ := D.space; IsProbabilityMeasure D.μ
  scalar : ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U, D.scalar s = 1

variable {D : RatioIntegral σ i j}

theorem Trivial.translate (hd : D.Trivial) (hσ : σ.IsUnitary)
    (h : (labeling S).pos i = (labeling S).pos j) :
    ∃ A, D.Normalizes A ∧ ∀ t F g, (evaluate A t F).val g = F.val (g * (i.lift.ratio j.lift).rep) := by
  let _ := D.space
  let _ := hd.probability
  let w := i.lift.ratio j.lift
  have hw := w.carries_of_empty D.law D.opp (empty_of_same h)
  have hk := ratio_compact i j
  let A := w.leftFamily (i.lift.act σ) (i.lift.parameter 0) hw hk
  have ha := w.normalizedBy_leftFamily (i.lift.act σ) (i.lift.parameter 0)
    (i.lift.act_unitary hσ) hw hk
  obtain ⟨U, ho, hn, he⟩ := hd.scalar
  refine ⟨A, ⟨ha.regular, ?_⟩, ?_⟩
  · apply A.mero.eqOn_of_open (D.J.scale D.mero).mero ho hn
    rintro t ⟨ht, -, -, hj⟩ F _
    have hj' := w.eq_left_of_fromIntegral (i.lift.act σ) t (i.lift.parameter 0) hw D.integral hj
    simp only [MeromorphicFamily.scale, he t ht, one_smul, hj']
    rfl
  · intro t F g
    rw [evaluate, ratioOperator_apply]
    rfl

theorem Trivial.identity {D : RatioIntegral σ i i} (hd : D.Trivial) (hσ : σ.IsUnitary)
    {A : RatioFamily σ i i} (hA : D.Normalizes A) (t : S.ComplexDual)
    (ht : ∀ X, (t X).re = 0) : evaluate A t = Representation.IntertwiningMap.id _ := by
  obtain ⟨B, hB, hb⟩ := hd.translate hσ rfl
  have he := hA.unique hB hσ (ν := i.lift.parameter t) (fun X => ht (i.lift.split X))
  rw [evaluate, he]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  change (evaluate B t F).val g = F.val g
  simpa only [ratio, mul_inv_cancel, mul_one] using hb t F g

end RatioIntegral
end CompactLabel
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
