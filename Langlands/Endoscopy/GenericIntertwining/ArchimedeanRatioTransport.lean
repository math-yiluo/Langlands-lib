import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralSystem

/-! # Transport within a chamber of smooth ratio integrals -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Set
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {i j : CompactLabel S}

namespace RatioIntegral

variable {E : RatioIntegral σ i j}

/-- Uniqueness at any point regular for both normalizations. -/
theorem Normalizes.eq_of_mem {A B : RatioFamily σ i j}
    (hA : E.Normalizes A) (hB : E.Normalizes B) (hσ : σ.IsUnitary)
    {s : i.pair.ComplexDual} (ha : s ∈ A.regular) (hb : s ∈ B.regular) :
    A.op s = B.op s :=
  (hA.agrees.trans hB.agrees.symm).specialize (i.lift.act_unitary hσ)
    (hA.regular.at_mem ha) (hB.regular.at_mem hb)

variable (hd : E.Trivial) (hs : (labeling S).pos i = (labeling S).pos j)

/-- The translation itself as the entire family on a ratio of equal chambers. -/
def Trivial.translation : RatioFamily σ i j :=
  letI := E.space
  letI := hd.probability
  let w := i.lift.ratio j.lift
  w.leftFamily (i.lift.act σ) (i.lift.parameter 0)
    (w.carries_of_empty E.law E.opp (empty_of_same hs)) (ratio_compact i j)

theorem Trivial.translation_regular : (hd.translation hs).regular = univ := rfl

theorem Trivial.translation_apply (t : S.ComplexDual)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) (g : G) :
    (evaluate (hd.translation hs) t F).val g = F.val (g * (i.lift.ratio j.lift).rep) := by
  rw [evaluate, ratioOperator_apply]
  rfl

theorem Trivial.normalizes_translation (hσ : σ.IsUnitary) : E.Normalizes (hd.translation hs) := by
  let := E.space
  let := hd.probability
  let w := i.lift.ratio j.lift
  have hw := w.carries_of_empty E.law E.opp (empty_of_same hs)
  have hk := ratio_compact i j
  let A := w.leftFamily (i.lift.act σ) (i.lift.parameter 0) hw hk
  have ha := w.normalizedBy_leftFamily (i.lift.act σ) (i.lift.parameter 0)
    (i.lift.act_unitary hσ) hw hk
  obtain ⟨U, ho, hn, he⟩ := hd.scalar
  change E.Normalizes A
  refine ⟨ha.regular, ?_⟩
  apply A.mero.eqOn_of_open (E.J.scale E.mero).mero ho hn
  rintro t ⟨ht, -, -, hj⟩ F _
  have hj' := w.eq_left_of_fromIntegral (i.lift.act σ) t (i.lift.parameter 0) hw E.integral hj
  simp only [MeromorphicFamily.scale, he t ht, one_smul, hj']
  rfl

end RatioIntegral

variable {D : ∀ i j, RatioIntegral σ i j} (h : IntegralSystem D)

/-- Exact ratio transport, normalized with scalar one. The target is the
model indexed by `j`, not the twice transported model. -/
def IntegralSystem.chamberTransport (hs : (labeling S).pos i = (labeling S).pos j)
    (t : S.ComplexDual) :=
  evaluate ((h.same i j hs).translation hs) t

theorem IntegralSystem.chamberTransport_apply (hs : (labeling S).pos i = (labeling S).pos j)
    (t : S.ComplexDual)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) (g : G) :
    (h.chamberTransport hs t F).val g = F.val (g * (i.lift.ratio j.lift).rep) :=
  (h.same i j hs).translation_apply hs t F g

namespace Normalization

variable (A : Normalization D)

/-- Enlarge the regular domains in the equal-chamber case by using the
entire translation family, keeping the other chosen families. -/
def extendTranslations : Normalization D := by
  classical
  let f : ∀ i j, RatioFamily σ i j := fun i j =>
    if hs : (labeling S).pos i = (labeling S).pos j
    then (h.same i j hs).translation hs else A.family i j
  refine ⟨f, fun i j => ?_⟩
  dsimp only [f]
  split_ifs with hs
  · exact (h.same i j hs).normalizes_translation hs h.unitary
  · exact A.normalizes i j

theorem extendTranslations_domain (hs : (labeling S).pos i = (labeling S).pos j) :
    (A.extendTranslations h).system.domain i j = univ := by
  change i.lift.parameter ⁻¹' ((A.extendTranslations h).family i j).regular = univ
  simp [extendTranslations, hs, RatioIntegral.Trivial.translation_regular]

theorem mem_extendTranslations {t : S.ComplexDual} (ht : t ∈ A.system.domain i j) :
    t ∈ (A.extendTranslations h).system.domain i j := by
  by_cases hs : (labeling S).pos i = (labeling S).pos j
  · rw [A.extendTranslations_domain h hs]
    exact mem_univ _
  · change i.lift.parameter t ∈ ((A.extendTranslations h).family i j).regular
    change i.lift.parameter t ∈ (A.family i j).regular at ht
    simpa only [extendTranslations, dite_eq_right hs] using ht

theorem extendTranslations_op (hs : (labeling S).pos i = (labeling S).pos j) (t : S.ComplexDual) :
    (A.extendTranslations h).system.op i j t = h.chamberTransport hs t := by
  change evaluate ((A.extendTranslations h).family i j) t = h.chamberTransport hs t
  simp only [extendTranslations, dite_eq_left hs, IntegralSystem.chamberTransport]

theorem extendTranslations_eq {t : S.ComplexDual} (ht : t ∈ A.system.domain i j) :
    (A.extendTranslations h).system.op i j t = A.system.op i j t := by
  change evaluate ((A.extendTranslations h).family i j) t = evaluate (A.family i j) t
  unfold evaluate
  rw [RatioIntegral.Normalizes.eq_of_mem ((A.extendTranslations h).normalizes i j)
    (A.normalizes i j) h.unitary (A.mem_extendTranslations h ht) ht]

include h in
/-- Three consecutive ratios multiply on the regular sets of the three factors
and the direct operator; no regularity of an intermediate product is needed. -/
theorem product_three (i j k l : CompactLabel S) {t : S.ComplexDual}
    (hij : t ∈ A.system.domain i j) (hjk : t ∈ A.system.domain j k)
    (hkl : t ∈ A.system.domain k l) (hil : t ∈ A.system.domain i l) :
    (A.system.op k l t).comp ((A.system.op j k t).comp (A.system.op i j t)) =
      A.system.op i l t := by
  let B := A.system
  let top (a : CompactLabel S) : TopologicalSpace
      ↥(a.pair.normalizedInductionSmooth (a.lift.act σ) (a.lift.parameter t)) :=
    a.pair.smoothInductionTopology (a.lift.act σ) (a.lift.parameter t)
  have hm := ((B.mero k l).comp_meromorphic
    ((B.mero j k).comp_meromorphic (B.mero i j) (h.admissible j)) (h.admissible k))
  refine hm.eq_of_imaginary (B.mero i l)
    ⟨⟨⟨B.zero_mem i j, B.zero_mem j k⟩, B.zero_mem k l⟩, B.zero_mem i l⟩
    (fun s _ hs => ?_) (i.lift.act_unitary h.unitary) ⟨⟨⟨hij, hjk⟩, hkl⟩, hil⟩
    ((B.continuous k l t hkl).comp ((B.continuous j k t hjk).comp (B.continuous i j t hij)))
    (B.continuous i l t hil)
  change (A.system.op k l s).comp ((A.system.op j k s).comp (A.system.op i j s)) = _
  rw [A.product h i j k (B.imaginary i j s hs) (B.imaginary j k s hs) (B.imaginary i k s hs)]
  exact A.product h i k l (B.imaginary i k s hs) (B.imaginary k l s hs) (B.imaginary i l s hs)

/-- A ratio between two chambers commutes with transport of both endpoint
labels within their respective chambers. The two ratios need to be regular,
not the third ratio used in the comparison on the imaginary locus. -/
theorem conjugation {i' j' : CompactLabel S}
    (hi : (labeling S).pos i = (labeling S).pos i')
    (hj : (labeling S).pos j = (labeling S).pos j') {t : S.ComplexDual}
    (hij : t ∈ A.system.domain i j) (hij' : t ∈ A.system.domain i' j') :
    (h.chamberTransport hj t).comp (A.system.op i j t) =
      (A.system.op i' j' t).comp (h.chamberTransport hi t) := by
  let N := A.extendTranslations h
  let B := N.system
  let top (a : CompactLabel S) : TopologicalSpace
      ↥(a.pair.normalizedInductionSmooth (a.lift.act σ) (a.lift.parameter t)) :=
    a.pair.smoothInductionTopology (a.lift.act σ) (a.lift.parameter t)
  have h₁ : t ∈ B.domain i j := A.mem_extendTranslations h hij
  have h₂ : t ∈ B.domain j j' := by
    change t ∈ N.system.domain j j'
    rw [A.extendTranslations_domain h hj]
    exact mem_univ _
  have h₃ : t ∈ B.domain i i' := by
    change t ∈ N.system.domain i i'
    rw [A.extendTranslations_domain h hi]
    exact mem_univ _
  have h₄ : t ∈ B.domain i' j' := A.mem_extendTranslations h hij'
  have hm := (B.mero j j').comp_meromorphic (B.mero i j) (h.admissible j)
  have hm' := (B.mero i' j').comp_meromorphic (B.mero i i') (h.admissible i')
  have he : (B.op j j' t).comp (B.op i j t) = (B.op i' j' t).comp (B.op i i' t) := by
    refine hm.eq_of_imaginary hm'
      ⟨⟨B.zero_mem i j, B.zero_mem j j'⟩, B.zero_mem i i', B.zero_mem i' j'⟩
      (fun s _ hs => ?_) (i.lift.act_unitary h.unitary) ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      ((B.continuous j j' t h₂).comp (B.continuous i j t h₁))
      ((B.continuous i' j' t h₄).comp (B.continuous i i' t h₃))
    change (N.system.op j j' s).comp (N.system.op i j s) =
      (N.system.op i' j' s).comp (N.system.op i i' s)
    rw [N.product h i j j' (B.imaginary i j s hs) (B.imaginary j j' s hs)
        (B.imaginary i j' s hs),
      N.product h i i' j' (B.imaginary i i' s hs) (B.imaginary i' j' s hs)
        (B.imaginary i j' s hs)]
  change (N.system.op j j' t).comp (N.system.op i j t) =
    (N.system.op i' j' t).comp (N.system.op i i' t) at he
  simpa only [N, A.extendTranslations_op h hj, A.extendTranslations_op h hi,
    A.extendTranslations_eq h hij, A.extendTranslations_eq h hij'] using he

end Normalization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
