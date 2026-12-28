import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDirectionProducts

/-! # Comparing root volumes by products along galleries -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive _root_.MeasureTheory Set Module
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases

open WeylLift WeylLift.CompactLabel

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩
private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

/-- The second choice of root volumes is the indicated multiple of the first. -/
def RelativeVolume (B C : RootBases S) (r s : ℝ≥0) (i j : CompactLabel S) (d : ℝ≥0) : Prop :=
  C.quotient s i.lift j.lift = d • B.quotient r i.lift j.lift

namespace RelativeVolume

variable {B C : RootBases S} {r s d e : ℝ≥0} {i j k l n : CompactLabel S}

theorem same (h : (labeling S).pos i = (labeling S).pos j) : B.RelativeVolume C r s i j 1 := by
  have he := empty_of_same h
  let w := i.lift.ratio j.lift
  have := B.probability r i.lift j.lift he
  have := C.probability s i.lift j.lift he
  unfold RelativeVolume
  rw [one_smul]
  ext V
  by_cases hv : V.Nonempty
  · obtain ⟨x,hx⟩ := hv
    have hu : V = univ := eq_univ_of_forall fun y => by
      have hy := (w.class_eq_one w.hasOppositeRepresentatives he x).trans
        (w.class_eq_one w.hasOppositeRepresentatives he y).symm
      exact hy ▸ hx
    rw [hu, measure_univ, measure_univ]
  · rw [Set.not_nonempty_iff_eq_empty.mp hv, measure_empty, measure_empty]

variable (hr : r ≠ 0) (hs : s ≠ 0)
include hr hs

/-- Both systems factor under the very same chart determined by the three lifts. -/
theorem comp (hb : (labeling S).Between i j k) (h₁ : B.RelativeVolume C r s i j d)
    (h₂ : B.RelativeVolume C r s j k e) : B.RelativeVolume C r s i k (d * e) := by
  have h := (i.lift.between_iff_noCancellation j.lift k.lift).mp hb
  let a := i.lift.ratio j.lift
  let b := j.lift.ratio k.lift
  let c := i.lift.ratio k.lift
  have hz : c.rep = b.rep * a.rep * ((1 : i.pair.zeroLeviSubgroup) : G) :=
    (i.lift.ratio_rep j.lift k.lift).trans (mul_one _).symm
  let p := h.product a.hasOppositeRepresentatives b.hasOppositeRepresentatives 1 hz
  have hp (A : RootBases S) (t : ℝ≥0) (ht : t ≠ 0) :
      MeasurePreserving (p.oppositeProduct h).chart
        ((A.quotient t i.lift j.lift).prod (A.quotient t j.lift k.lift))
        (A.quotient t i.lift k.lift) := by
    have := A.additive_haar t j.lift k.lift ht
    have := A.additive_haar t i.lift k.lift ht
    exact p.measurePreserving_expDomain h (A.sum_preserving t i.lift j.lift k.lift p h)
  have := B.sigmaFinite r j.lift k.lift hr
  unfold RelativeVolume at h₁ h₂ ⊢
  rw [← (hp C s hs).map_eq, h₁, h₂, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ (hp B r hr).measurable.aemeasurable, (hp B r hr).map_eq]

theorem move (hi : (labeling S).pos i = (labeling S).pos l)
    (hj : (labeling S).pos j = (labeling S).pos n) (h : B.RelativeVolume C r s l n d) :
    B.RelativeVolume C r s i j d := by
  have h₁ : (labeling S).Between i l j := fun _ ht => hi ▸ ht.1
  have h₂ : (labeling S).Between l n j := fun _ ht => hj ▸ ht.2
  simpa only [one_mul, mul_one] using comp hr hs h₁ (same hi) (comp hr hs h₂ h (same hj.symm))

/-- Only one pair of labels needs to be checked at each oriented wall.
The set `U` restricts the directions on which the hypotheses are needed. -/
theorem gallery (U : Set (Dual ℝ S.splitPart)) (f : Dual ℝ S.splitPart → ℝ≥0)
    (wall : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
      RootArrangement.Wall ((labeling S).pos (chamber X)) α →
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
      α ∈ U → ∃ l n, (labeling S).pos (chamber X) = (labeling S).pos l ∧
        (labeling S).pos (chamber Y) = (labeling S).pos n ∧ B.RelativeVolume C r s l n (f α))
    (hU : ∀ α ∈ (labeling S).crossings i j, α ∈ U) :
    B.RelativeVolume C r s i j (∏ α ∈ (labeling S).crossings i j, f α) := by
  classical
  refine CompactLabel.induction (fun l n => (∀ α ∈ (labeling S).crossings l n, α ∈ U) →
    B.RelativeVolume C r s l n (∏ α ∈ (labeling S).crossings l n, f α)) ?_ ?_ ?_ i j hU
  · intro l n he _
    rw [(labeling S).crossings_empty l n he, Finset.prod_empty]
    exact same he
  · rintro X Y ⟨α,ha,hw,he⟩ ht
    rw [RootArrangement.Labeling.crossings_single ha he] at ht ⊢
    rw [Finset.prod_singleton]
    obtain ⟨l,n,hl,hn,h⟩ := wall X Y α ha hw he (ht α (Finset.mem_singleton_self _))
    exact move hr hs hl hn h
  · intro l n m hb h₁ h₂ ht
    rw [hb.crossings_prod]
    rw [hb.crossings_union] at ht
    exact comp hr hs hb (h₁ fun α ha => ht α (Finset.mem_union_left _ ha))
      (h₂ fun α ha => ht α (Finset.mem_union_right _ ha))

end RelativeVolume
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases
