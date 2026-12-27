import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSystem

/-! # Smooth normalizations for root integrals -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

namespace WeylLift.CompactLabel

variable {i j k : CompactLabel S} {D : ∀ i j, RatioIntegral σ i j}

/-- Smooth holomorphy of all the chosen families on their regular sets. -/
def Normalization.Smooth (A : Normalization D) : Prop :=
  ∀ i j, (A.family i j).SmoothHolomorphic

namespace RatioIntegral

/-- Existence for an individual pair of labels. -/
def HasSmooth (d : RatioIntegral σ i j) : Prop :=
  ∃ A, d.Normalizes A ∧ A.SmoothHolomorphic

variable {d : RatioIntegral σ i j} {e : RatioIntegral σ j k} {f : RatioIntegral σ i k}

theorem Trivial.hasSmooth (hd : d.Trivial) (hσ : σ.IsUnitary)
    (h : (labeling S).pos i = (labeling S).pos j) : d.HasSmooth := by
  let _ := d.space
  let _ := hd.probability
  let w := i.lift.ratio j.lift
  have hw := w.carries_of_empty d.law d.opp (empty_of_same h)
  have hk := ratio_compact i j
  let A := w.leftFamily (i.lift.act σ) (i.lift.parameter 0) hw hk
  have ha := w.normalizedBy_leftFamily (i.lift.act σ) (i.lift.parameter 0)
    (i.lift.act_unitary hσ) hw hk
  obtain ⟨U, ho, hn, he⟩ := hd.scalar
  refine ⟨A, ⟨ha.regular, ?_⟩, w.smoothHolomorphic_left _ _ hw hk⟩
  · apply A.mero.eqOn_of_open (d.J.scale d.mero).mero ho hn
    rintro t ⟨ht, -, -, hj⟩ F _
    have hj' := w.eq_left_of_fromIntegral (i.lift.act σ) t (i.lift.parameter 0) hw d.integral hj
    simp only [MeromorphicFamily.scale, he t ht, one_smul, hj']
    rfl

theorem Compatible.hasSmooth (h : d.Compatible e f) (hσ : σ.IsUnitary)
    (hj : Admissible σ j) (hk : Admissible σ k) (hb : (labeling S).Between i j k)
    (h₁ : d.HasSmooth) (h₂ : e.HasSmooth) : f.HasSmooth := by
  obtain ⟨A,hA,sA⟩ := h₁
  obtain ⟨B,hB,sB⟩ := h₂
  unfold Normalizes at hA hB
  let _ := d.space
  let _ := e.space
  let _ := f.space
  let _ := d.borel
  let _ := e.borel
  let _ := f.borel
  let _ := d.finite
  let _ := e.finite
  let _ := f.finite
  let _ := d.sfinite
  let _ := e.sfinite
  obtain ⟨⟨p, hp⟩, W, ho, hn, hf⟩ := h
  have ha := i.lift.ratio_act j.lift σ
  have hx := i.lift.ratio_parameter j.lift 0
  have had : Langlands.Archimedean.IsAdmissible
      ((i.lift.ratio j.lift).act (i.lift.act σ)).action j.pair.zeroLevi.maximalCompact := by
    rw [ha]
    exact hj
  have hbd : Langlands.Archimedean.IsAdmissible
      ((j.lift.ratio k.lift).act ((i.lift.ratio j.lift).act (i.lift.act σ))).action
        k.pair.zeroLevi.maximalCompact := by
    rw [ha, j.lift.ratio_act k.lift σ]
    exact hk
  have hnc := (i.lift.between_iff_noCancellation j.lift k.lift).mp hb
  refine ⟨p.joinFamily A (B.changeSource ha.symm hx.symm) had hbd, ?_,
    p.smoothHolomorphic_join had hbd (i.lift.act_unitary hσ)
      (hB.changeSource ha.symm hx.symm).regular sA (sB.changeSource ha.symm hx.symm)⟩
  exact p.normalizedBy_join (A := A) (J := d.J) (L := f.J) (μ := d.μ) (η := e.μ) (ξ := f.μ)
    had hbd (i.lift.act_unitary hσ) d.law e.law f.law
    d.opp e.opp f.opp hnc hp d.integral (e.integral.changeSource ha.symm hx.symm)
    f.integral f.mero ho hn hf hA (hB.changeSource ha.symm hx.symm)

end RatioIntegral

/-- Smooth normalization needs only the adjacent case in addition to the
ordinary integral system conditions. -/
theorem IntegralSystem.exists_smooth (h : IntegralSystem D)
    (hw : ∀ X Y, (labeling S).Adjacent (chamber X) (chamber Y) →
      (D (chamber X) (chamber Y)).HasSmooth) : ∃ A : Normalization D, A.Smooth := by
  have hall : ∀ i j, (D i j).HasSmooth := by
    refine CompactLabel.induction (fun i j => (D i j).HasSmooth) ?_ hw ?_
    · exact fun i j he => (h.same i j he).hasSmooth h.unitary he
    · exact fun i j k hb => (h.compatible i j k hb).hasSmooth h.unitary
        (h.admissible j) (h.admissible k) hb
  unfold RatioIntegral.HasSmooth at hall
  choose A hA hs using hall
  exact ⟨⟨A, hA⟩, hs⟩

end WeylLift.CompactLabel

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {r : ℝ≥0} (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)

/-- Every smooth coefficient of a smooth normalization has a global
meromorphic continuation with the indicated dense open regular set. -/
theorem RootBases.meromorphic_smooth (B : RootBases S) (c : RatioMultiplier S)
    {A : Normalization (B.integral hr hi hu c)} (h : A.Smooth) (i j : CompactLabel S)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter 0))
    (L : j.pair.normalizedInductionSmooth ((i.lift.ratio j.lift).act (i.lift.act σ))
      ((i.lift.ratio j.lift).parameter (i.lift.parameter 0)) →ₗ[ℂ] ℂ)
    (hL : Continuous[j.pair.smoothInductionTopology ((i.lift.ratio j.lift).act (i.lift.act σ))
      ((i.lift.ratio j.lift).parameter (i.lift.parameter 0)), inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, i.pair.ComplexDual) (smoothPictureCoefficient (i.lift.parameter 0)
      ((i.lift.ratio j.lift).parameter (i.lift.parameter 0)) (A.family i j).op F L)
      (A.family i j).regular :=
  (h i j).meromorphic (a := B.continuation hr hi hu i j) (hc := c.mero i j)
    (i.lift.act_unitary hu) (A.normalizes i j) F L hL

namespace RootSpectrum

variable (D : RootSpectrum S) (B : RootBases S)

/-- Choose a smooth normalization of all the root integrals using only the
same wall tests that give inversion. -/
theorem exists_smooth (hc : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ) :
    ∃ A : Normalization (B.integral hr hi hu D.multiplier), A.Smooth := by
  apply (D.system_of_tests B hr hi hu hc ht tests).exists_smooth
  rintro X Y ⟨α, ha, hw, he⟩
  let i := chamber X
  let j := chamber Y
  have hrep := chamber_ratio_rep X Y
  obtain ⟨δ, hd, hδ⟩ := D.traceAxis ht i j ha he
  obtain ⟨hf, -⟩ := (labeling S).crossings_cross i j ha he
  have hlost : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  have hn := inversions_nonempty (i := i) (j := j) ha hlost
  obtain ⟨L,T,h,h',hT⟩ := Wall.exists_refinements hrep hd hn hδ
  have hadm := i.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _
    (i.lift.act_irreducible hi) (i.lift.act_unitary hu)
  have hnorm := B.normalize_of_tests r i.lift j.lift h h' hrep hr rfl rfl hc
    (i.lift.act_unitary hu) hadm (D.axisAt_ne i (((labeling S).chamber i).subset ha))
    hT hd hδ (tests X Y α ha hw he)
  obtain ⟨A,_,hf,_,U,_,hp⟩ := hnorm
  have hH := D.axisAt_ne i (((labeling S).chamber i).subset ha)
  let x := i.lift.parameter 0
  refine ⟨hp.forwardFamily hH x, ?_, A.smoothHolomorphic_wall hH (D.blocks α).forward_meromorphic
    (i.lift.act_unitary hu) hf hp.forward x⟩
  exact RatioIntegral.normalizes_of_integral (A.normalizedBy_wall hH (D.blocks α).forward_meromorphic
    (i.lift.act_unitary hu) hf hp.forward x) (A.family_fromIntegral x)
    ⟨univ, isOpen_univ, univ_nonempty, fun t _ => ((D.scalar_cross i j ha he).1 t).symm⟩

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
