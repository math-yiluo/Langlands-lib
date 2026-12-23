import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberTransport

/-! # Normalized smooth integrals for ratios of compact lifts -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open _root_.MeasureTheory Set
open scoped Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

/-- A family on the split dual of the source label, before identifying its target. -/
abbrev RatioFamily (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) (i j : CompactLabel S) :=
  (i.lift.ratio j.lift).MeromorphicFamily (i.lift.act σ) (i.lift.parameter 0)

/-- Admissibility of the representation transported to a label. -/
def Admissible (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) (i : CompactLabel S) : Prop :=
  Langlands.Archimedean.IsAdmissible (i.lift.act σ).action i.pair.zeroLevi.maximalCompact

/-- The integral continuation and its meromorphic scalar multiplier.
The two regular domains may differ. -/
structure RatioIntegral (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) (i j : CompactLabel S) where
  [space : MeasurableSpace (i.lift.ratio j.lift).domain]
  [borel : BorelSpace (i.lift.ratio j.lift).domain]
  μ : Measure (i.lift.ratio j.lift).domain
  [sfinite : SFinite μ]
  [finite : IsFiniteMeasureOnCompacts μ]
  law : (i.lift.ratio j.lift).MeasureLaw μ
  opp : (i.lift.ratio j.lift).HasOppositeRepresentatives
  scalar : i.pair.ComplexDual → ℂ
  domain : Set i.pair.ComplexDual
  mero : IsMeromorphicOn 𝓘(ℂ, i.pair.ComplexDual) scalar domain
  J : RatioFamily σ i j
  integral : J.FromIntegral μ

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {i j k : CompactLabel S}

/-- Evaluate on the common parameter space and identify the target. -/
def evaluate (A : RatioFamily σ i j) (t : S.ComplexDual) :=
  i.lift.ratioOperator j.lift (σ := σ) (t := t) (A.op (i.lift.parameter t))

namespace RatioIntegral

/-- An extension regular at all imaginary twists of the scaled integral. -/
abbrev Normalizes (D : RatioIntegral σ i j) (A : RatioFamily σ i j) : Prop :=
  A.NormalizedBy D.J D.mero

/-- A product chart transporting the product of two quotient measures to the third. -/
def ProductChart {P Q T : ParabolicPair R} (a : WeylLift P Q) (b : WeylLift Q T)
    (w : WeylLift P T) [ma : MeasurableSpace a.domain] [mb : MeasurableSpace b.domain]
    [mw : MeasurableSpace w.domain] (μ : Measure a.domain) (η : Measure b.domain)
    (ξ : Measure w.domain) : Prop :=
  ∃ p : Product a b w, MeasurePreserving p.chart (μ.prod η) ξ

/-- Two separate multiplicativity conditions, for integration and for scalars.
The latter only has to hold on a nonempty open set. -/
def Compatible (D : RatioIntegral σ i j) (E : RatioIntegral σ j k)
    (F : RatioIntegral σ i k) : Prop :=
  ProductChart (i.lift.ratio j.lift) (j.lift.ratio k.lift) (i.lift.ratio k.lift)
    (ma := D.space) (mb := E.space) (mw := F.space) D.μ E.μ F.μ ∧
  ∃ W : Set i.pair.ComplexDual, IsOpen W ∧ W.Nonempty ∧
    ∀ t ∈ W, F.scalar t = D.scalar t * E.scalar ((i.lift.ratio j.lift).parameter t)

variable {D : RatioIntegral σ i j} {E : RatioIntegral σ j k} {F : RatioIntegral σ i k}
  {A : RatioFamily σ i j} {B : RatioFamily σ j k} {C : RatioFamily σ i k}

theorem Normalizes.unique {B : RatioFamily σ i j} (hA : D.Normalizes A) (hB : D.Normalizes B)
    (hσ : σ.IsUnitary) {ν : i.pair.ComplexDual} (hν : ∀ X, (ν X).re = 0) :
    A.op ν = B.op ν :=
  by
    unfold Normalizes at hA hB
    exact (hA.agrees.trans hB.agrees.symm).specialize (i.lift.act_unitary hσ)
      (hA.regular.at_imaginary hν) (hB.regular.at_imaginary hν)

/-- Composition in the length-additive case constructs a normalization and
identifies the composite at every twist, using that particular extension. -/
theorem Compatible.join (h : D.Compatible E F) (hσ : σ.IsUnitary)
    (hj : Admissible σ j) (hk : Admissible σ k) (hb : (labeling S).Between i j k)
    (hA : D.Normalizes A) (hB : E.Normalizes B) :
    ∃ C, F.Normalizes C ∧ ∀ t, (evaluate B t).comp (evaluate A t) = evaluate C t := by
  unfold Normalizes at hA hB
  let _ := D.space
  let _ := E.space
  let _ := F.space
  let _ := D.borel
  let _ := E.borel
  let _ := F.borel
  let _ := D.finite
  let _ := E.finite
  let _ := F.finite
  let _ := D.sfinite
  let _ := E.sfinite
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
    i.lift.ratioOperator_comp j.lift k.lift p A B⟩
  exact p.normalizedBy_join (A := A) (J := D.J) (L := F.J) (μ := D.μ) (η := E.μ) (ξ := F.μ)
    had hbd (i.lift.act_unitary hσ) D.law E.law F.law
    D.opp E.opp F.opp hnc hp D.integral (E.integral.changeSource ha.symm hx.symm)
    F.integral F.mero ho hn hf hA (hB.changeSource ha.symm hx.symm)

/-- At imaginary twists the direct extension can be chosen independently. -/
theorem Compatible.comp (h : D.Compatible E F) (hσ : σ.IsUnitary)
    (hj : Admissible σ j) (hk : Admissible σ k) (hb : (labeling S).Between i j k)
    (hA : D.Normalizes A) (hB : E.Normalizes B) (hC : F.Normalizes C)
    (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0) :
    (evaluate B t).comp (evaluate A t) = evaluate C t := by
  obtain ⟨L, hL, he⟩ := h.join hσ hj hk hb hA hB
  rw [he, evaluate, hL.unique hC hσ (ν := i.lift.parameter t) (fun X => ht (i.lift.split X))]
  rfl

end RatioIntegral

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
