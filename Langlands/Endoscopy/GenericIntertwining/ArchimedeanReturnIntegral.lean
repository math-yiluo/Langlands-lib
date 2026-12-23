import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallNormalization

/-! # Passage from normalized opposite continuations to a reversible pair of ratios -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open _root_.MeasureTheory Set Function
open scoped Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

namespace MeromorphicFamily

variable {w w' : WeylLift P Q} {π π' : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x x' : P.ComplexDual}

/-- Transport a family when the lift and the inducing data are identified. -/
def reindex (A : w.MeromorphicFamily π x) (h : w = w') (hπ : π = π') (hx : x = x') :
    w'.MeromorphicFamily π' x' := h ▸ A.changeSource hπ hx

theorem reindex_apply (A : w.MeromorphicFamily π x) (h : w = w') (hπ : π = π') (hx : x = x')
    {s s' : P.ComplexDual} (hs : s = s')
    {F : P.normalizedInductionSmooth π s} {F' : P.normalizedInductionSmooth π' s'}
    (hF : HEq F.val F'.val) :
    HEq ((A.reindex h hπ hx).op s' F').val (A.op s F).val := by
  subst w'
  exact A.changeSource_apply hπ hx hs hF

theorem NormalizedBy.reindex {A J : w.MeromorphicFamily π x}
    {c : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
    {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}
    (ha : A.NormalizedBy J hc) (h : w = w') (hπ : π = π') (hx : x = x') :
    (A.reindex h hπ hx).NormalizedBy (J.reindex h hπ hx) hc := by
  subst w'
  exact ha.changeSource hπ hx

/-- Use the measure of the return ratio as a measure for the inverse lift. -/
@[instance_reducible] def pullSpace (h : w = w') (m : MeasurableSpace w'.domain) :
    MeasurableSpace w.domain := h.symm ▸ m

def pullMeasure (h : w = w') [m : MeasurableSpace w'.domain] (μ : Measure w'.domain) :
    @Measure w.domain (pullSpace h m) := by
  subst w'
  exact μ

theorem FromIntegral.reindex [m : MeasurableSpace w'.domain] {μ : Measure w'.domain}
    {A : w.MeromorphicFamily π x} (h : w = w') (hπ : π = π') (hx : x = x')
    (ha : let _ := pullSpace h m; A.FromIntegral (pullMeasure h μ)) :
    (A.reindex h hπ hx).FromIntegral μ := by
  subst w'
  exact FromIntegral.changeSource ha hπ hx

end MeromorphicFamily

namespace CompactLabel

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {i j : CompactLabel S}

/-- Identify the return from the inverse lift with the normalization on the reverse ratio. -/
def backward (B : (i.lift.ratio j.lift).inverseLift.MeromorphicFamily
    ((i.lift.ratio j.lift).act (i.lift.act σ)) ((i.lift.ratio j.lift).parameter (i.lift.parameter 0))) :
    RatioFamily σ j i :=
  B.reindex (i.lift.ratio_inverse j.lift) (i.lift.ratio_act j.lift σ) (i.lift.ratio_parameter j.lift 0)

private theorem section_exists {π π' : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
    {s s' : P.ComplexDual} (hπ : π = π') (hs : s = s') (F' : P.normalizedInductionSmooth π' s') :
    ∃ F : P.normalizedInductionSmooth π s, HEq F.val F'.val := by
  subst π' s'
  exact ⟨F', HEq.rfl⟩

theorem evaluate_backward (A : RatioFamily σ i j)
    (B : (i.lift.ratio j.lift).inverseLift.MeromorphicFamily
      ((i.lift.ratio j.lift).act (i.lift.act σ)) ((i.lift.ratio j.lift).parameter (i.lift.parameter 0)))
    (t : S.ComplexDual)
    (h : RightInverse ((i.lift.ratio j.lift).returning
        (B.op ((i.lift.ratio j.lift).parameter (i.lift.parameter t)))) (A.op (i.lift.parameter t)))
    (F) : evaluate A t (evaluate (backward B) t F) = F := by
  obtain ⟨F', hF⟩ := section_exists (i.lift.ratio_act j.lift σ) (i.lift.ratio_parameter j.lift t) F
  have he : evaluate (backward B) t F = (i.lift.ratio j.lift).returning
      (B.op ((i.lift.ratio j.lift).parameter (i.lift.parameter t))) F' := by
    apply Subtype.ext
    rw [evaluate, ratioOperator_apply, returning_apply]
    exact eq_of_heq (B.reindex_apply (i.lift.ratio_inverse j.lift) (i.lift.ratio_act j.lift σ)
      (i.lift.ratio_parameter j.lift 0) (i.lift.ratio_parameter j.lift t) hF)
  apply Subtype.ext
  rw [he, evaluate, ratioOperator_apply, h F']
  exact eq_of_heq hF

namespace RatioIntegral

variable {D : RatioIntegral σ i j} {E : RatioIntegral σ j i}

/-- Compare to an independent continuation and scalar on a nonempty open set. -/
theorem normalizes_of_integral {A J : RatioFamily σ i j} {c : i.pair.ComplexDual → ℂ}
    {U : Set i.pair.ComplexDual} {hc : IsMeromorphicOn 𝓘(ℂ, i.pair.ComplexDual) c U}
    (ha : A.NormalizedBy J hc) (hj : let _ := D.space; J.FromIntegral D.μ)
    (he : ∃ W, IsOpen W ∧ W.Nonempty ∧ EqOn c D.scalar W) : D.Normalizes A := by
  let _ := D.space
  let _ := D.borel
  let _ := D.finite
  obtain ⟨W, ho, hn, he⟩ := he
  have hag : J.Agrees D.J := J.unique D.J D.law D.opp hj D.integral
  refine ⟨ha.regular, ha.agrees.trans ?_⟩
  apply (J.scale hc).mero.eqOn_of_open (D.J.scale D.mero).mero ho hn
  rintro t ⟨ht, ⟨-, hJ⟩, -, hK⟩ F hF
  simp only [MeromorphicFamily.scale, inPicture_smul, he ht]
  exact congrArg (D.scalar t • ·) (hag t ⟨hJ, hK⟩ F hF)

/-- The two measures are those of the corresponding ratios. The continuations
and the scalar formulas used for the wall need only match meromorphically. -/
theorem reversible_of_wall
    {H : i.pair.splitPart} (hH : H ≠ 0) {L : WallSpectrum}
    {A : let _ := D.space; (i.lift.ratio j.lift).Continuation (i.lift.act σ) D.μ}
    {B : let _ := E.space
         let _ := MeromorphicFamily.pullSpace (i.lift.ratio_inverse j.lift) E.space
         (i.lift.ratio j.lift).inverseLift.Continuation ((i.lift.ratio j.lift).act (i.lift.act σ))
           (MeromorphicFamily.pullMeasure (i.lift.ratio_inverse j.lift) E.μ)}
    {hσ : (i.lift.act σ).IsUnitary} {hf : (i.lift.ratio j.lift).HeightAlong H}
    {hb : (i.lift.ratio j.lift).inverseLift.HeightAlong ((i.lift.ratio j.lift).split.symm H)}
    {U V} (h : let _ := D.space
               let _ := MeromorphicFamily.pullSpace (i.lift.ratio_inverse j.lift) E.space
               Wall.NormalizedPair A B L hσ hf hb U V)
    (hd : ∃ W, IsOpen W ∧ W.Nonempty ∧ EqOn (fun t : i.pair.ComplexDual => L.forward (t H)) D.scalar W)
    (he : ∃ W, IsOpen W ∧ W.Nonempty ∧ EqOn (fun t : j.pair.ComplexDual =>
      L.backward (t ((i.lift.ratio j.lift).split.symm H))) E.scalar W) : D.Reversible E := by
  let _ := D.space
  let _ := E.space
  let _ := MeromorphicFamily.pullSpace (i.lift.ratio_inverse j.lift) E.space
  let x := i.lift.parameter 0
  let y := (i.lift.ratio j.lift).parameter x
  refine ⟨h.forwardFamily hH x, backward (h.backwardFamily hH y), ?_, ?_, ?_⟩
  · exact normalizes_of_integral (A.normalizedBy_wall hH L.forward_meromorphic hσ hf h.forward x)
      (A.family_fromIntegral x) hd
  · have hH' : (i.lift.ratio j.lift).split.symm H ≠ 0 :=
      (map_ne_zero_iff _ (i.lift.ratio j.lift).split.symm.injective).mpr hH
    have hB := B.normalizedBy_wall hH' L.backward_meromorphic
      ((i.lift.ratio j.lift).act_unitary hσ) hb h.backward y
    exact normalizes_of_integral
      (hB.reindex (i.lift.ratio_inverse j.lift) (i.lift.ratio_act j.lift σ)
        (i.lift.ratio_parameter j.lift 0))
      (MeromorphicFamily.FromIntegral.reindex (i.lift.ratio_inverse j.lift)
        (i.lift.ratio_act j.lift σ) (i.lift.ratio_parameter j.lift 0) (B.family_fromIntegral y)) he
  · intro t ht F
    exact evaluate_backward _ _ t (h.imaginary (i.lift.parameter t) (ht (i.lift.split H))).2 F

end RatioIntegral
end CompactLabel
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
