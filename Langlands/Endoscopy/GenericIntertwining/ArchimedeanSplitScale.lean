import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInnerWall
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplementHaar

/-! # Scale factors for a split wall in an ambient group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  ArchimedeanFactors _root_.MeasureTheory
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S : ParabolicPair R}

namespace WeylLift

section Domain

variable (w : WeylLift P S) [MeasurableSpace w.domain] (μ η : Measure w.domain)

/-- Relative scale of invariant nonzero measures, used only under `quotientScale_spec`. -/
def quotientScale : ℝ≥0 := Classical.epsilon fun q : ℝ≥0 => 0 < q ∧ μ = q • η

variable [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]

theorem quotientScale_spec (hμ : w.MeasureLaw μ) (hm : μ ≠ 0) (hη : w.MeasureLaw η) (hn : η ≠ 0) :
    0 < w.quotientScale μ η ∧ μ = w.quotientScale μ η • η :=
  Classical.epsilon_spec (w.measure_eq_smul w.hasOppositeRepresentatives hμ.right hm hη.right hn)

theorem quotientScale_eq (hμ : w.MeasureLaw μ) (hm : μ ≠ 0) (hη : w.MeasureLaw η) (hn : η ≠ 0)
    {V : Set w.domain} (hV : η.real V ≠ 0) :
    (w.quotientScale μ η : ℝ) = μ.real V / η.real V := by
  apply (eq_div_iff hV).mpr
  have e := congrArg (fun ξ : Measure w.domain => ξ.real V)
    (w.quotientScale_spec μ η hμ hm hη hn).2
  simpa only [measureReal_nnreal_smul_apply] using e.symm

variable {w μ η} [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {a d : JacquetCell U}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {t : P.ComplexDual}
  {ω : Module.Dual ℂ σ.Space} {f : P.ComplexDual → ℂ} {r : ℂ}

/-- Change both the measure and the constant multiplying the spectral factor. -/
theorem IntegralComparison.change_scale (h : w.IntegralComparison σ t μ f r a d χ ω)
    (ht : ∀ X, (t X).re = 0) (hμ : w.MeasureLaw μ) (hm : μ ≠ 0)
    (hη : w.MeasureLaw η) (hn : η ≠ 0) (k : ℂˣ) :
    w.IntegralComparison σ t η (fun z => (k : ℂ) * f z)
      (r * (((w.quotientScale μ η : ℝ) : ℂ) / (k : ℂ))) a d χ ω := by
  obtain ⟨hq, he⟩ := w.quotientScale_spec μ η hμ hm hη hn
  rw [div_eq_mul_inv, mul_comm _ (k : ℂ)⁻¹]
  exact h.rescale ht hq he (fun z => (inv_mul_cancel_left₀ k.ne_zero (f z)).symm)

end Domain

variable {Q : ParabolicPair P.zeroLevi}

theorem imaginary_components {x : Q.ComplexDual} {y : P.ComplexDual}
    (ht : ∀ Z, (P.parabolicRefinementParameter Q x y Z).re = 0) :
    (∀ X, (x X).re = 0) ∧ ∀ Y, (y Y).re = 0 := by
  constructor
  · intro X
    simpa only [P.parabolicRefinementParameter_apply, map_zero, add_zero] using
      ht (P.refinementSplitEquiv Q (X, 0))
  · intro Y
    simpa only [P.parabolicRefinementParameter_apply, map_zero, zero_add] using
      ht (P.refinementSplitEquiv Q (0, Y))

theorem refinementMultiplier_eval (f : ℂ → ℂ) (H : Q.splitPart) :
    refinementMultiplier P Q (fun x => f (x H)) = fun t => f (t (P.refinementSplitEquiv Q (H, 0))) := by
  funext t
  obtain ⟨⟨x, y⟩, rfl⟩ := (refinementExponents P Q).surjective t
  change refinementMultiplier P Q _ (P.parabolicRefinementParameter Q x y) =
    f (P.parabolicRefinementParameter Q x y (P.refinementSplitEquiv Q (H, 0)))
  rw [refinementMultiplier_apply, P.parabolicRefinementParameter_apply, map_zero, add_zero]

end WeylLift

namespace SplitRadical

open WeylLift Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
  [MeasurableSpace w.domain] [BorelSpace w.domain] [MeasurableSpace w.ambient.domain]
  [BorelSpace w.ambient.domain] {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* P.zeroLeviSubgroup}

/-- The axis in the ambient split component has zero outer coordinate. -/
def ambientAxis (p : SplitRadical ι Q) (r : ℝ) : (P.refinement Q).splitPart :=
  P.refinementSplitEquiv Q (p.wallVector r, 0)

theorem refinement_pinned (p : SplitRadical ι Q) (b : WallBlock) (r : ℝ) :
    refinementMultiplier P Q (p.pinnedMultiplier b.grade r) = fun t =>
      WallSpectrum.pinned ⟨[(1, b)]⟩ (t (p.ambientAxis r)) := by
  have h := refinementMultiplier_eval (P := P) (Q := Q)
    (fun z => (b.grade.inverseArthur z)⁻¹) (p.wallVector r)
  simp only [ambientAxis, WallSpectrum.pinned_single]
  exact h

variable [MeasurableSpace F] [BorelSpace F]

theorem ambient_nonzero (p : SplitRadical ι Q) (μ : AdditiveHaarMeasure F) (w : WeylLift Q Q)
    [MeasurableSpace w.domain] [BorelSpace w.domain] [MeasurableSpace w.ambient.domain]
    [BorelSpace w.ambient.domain] : w.ambientMeasure (p.quotientMeasure μ w) ≠ 0 := by
  rw [ambientMeasure, Measure.map_ne_zero_iff w.continuous_quotientEquiv.measurable.aemeasurable,
    quotientMeasure, Measure.map_ne_zero_iff (p.continuous_quotient w).measurable.aemeasurable]
  exact NeZero.ne μ.measure

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {t : (P.refinement Q).ComplexDual}
  {ℓ : σ.Space →L[ℂ] ℂ} {j d' : JacquetCell U}
  {η : Measure w.ambient.domain} [IsFiniteMeasureOnCompacts η]

/-- The residual scalar multiplying the pinned operator with measure `η` and constant `k`. -/
def correction (p : SplitRadical ι Q) (μ : AdditiveHaarMeasure F) (w : WeylLift Q Q)
    [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
    (η : Measure w.ambient.domain) (k : ℂˣ) (b : WallBlock) (r : ℝ)
    (t : (P.refinement Q).ComplexDual) : ℂ :=
  b.grade.ratioAt (t (p.ambientAxis r)) *
    (((w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure μ w)) η : ℝ) : ℂ) / (k : ℂ))

/-- Checking one test volume suffices to cancel the scale correction. -/
theorem correction_eq (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
    (hη : w.ambient.MeasureLaw η) (hn : η ≠ 0) (μ : AdditiveHaarMeasure F) (k : ℂˣ)
    (b : WallBlock) (r : ℝ) (V : Set w.ambient.domain) (hV : η.real V ≠ 0)
    (hk : (k : ℂ) = (((w.ambientMeasure (p.quotientMeasure μ w)).real V / η.real V : ℝ) : ℂ)) :
    p.correction μ w η k b r t = b.grade.ratioAt (t (p.ambientAxis r)) := by
  have := p.finite_quotientMeasure μ hw
  have := w.finite_ambientMeasure (p.quotientMeasure μ w)
  have he := w.ambient.quotientScale_eq _ η (w.measureLaw_ambientMeasure _ (p.law μ hw))
    (p.ambient_nonzero μ w) hη hn hV
  rw [correction, he, ← hk, div_self k.ne_zero, mul_one]

set_option maxHeartbeats 1000000 in
theorem match_scale (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
    (ht : ∀ X, (t X).re = 0) (hη : w.ambient.MeasureLaw η) (hn : η ≠ 0)
    (μ : AdditiveHaarMeasure F) (k : ℂˣ) (b : WallBlock) (r : ℝ)
    (h : w.ambient.IntegralComparison (P.refinementCoefficient Q σ) t
      (w.ambientMeasure (p.quotientMeasure μ w)) (refinementMultiplier P Q (p.pinnedMultiplier b.grade r))
      (b.grade.ratioAt (t (p.ambientAxis r))) d' d' χ ℓ.toLinearMap) :
    w.ambient.IntegralComparison (P.refinementCoefficient Q σ) t η
      (fun z => (k : ℂ) * WallSpectrum.pinned ⟨[(1, b)]⟩ (z (p.ambientAxis r)))
      (p.correction μ w η k b r t) d' d' χ ℓ.toLinearMap := by
  have := p.finite_quotientMeasure μ hw
  have := w.finite_ambientMeasure (p.quotientMeasure μ w)
  rw [p.refinement_pinned] at h
  intro z N hN
  exact h.change_scale ht (w.measureLaw_ambientMeasure _ (p.law μ hw))
    (p.ambient_nonzero μ w) hη hn k hN

set_option maxHeartbeats 1500000 in
/-- The real split comparison at an imaginary ambient parameter for a prescribed volume. -/
theorem real_wall_of_tests {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b})
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (ht : ∀ X, (t X).re = 0) (hη : w.ambient.MeasureLaw η) (hn : η ≠ 0) (k : ℂˣ)
    (tests : w.ReflectedTests σ (p.quotientMeasure (realScaledMeasure c hc) w)
      ⟨[(1, (WallBlock.real a c hc (RealBlocks.singleCharacter d (by simp [hd]))))]⟩ (p.wallVector 1))
    (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ) :
    let L := (WallBlock.real a c hc (RealBlocks.singleCharacter d (by simp [hd])))
    w.ambient.IntegralComparison (P.refinementCoefficient Q σ) t η
      (fun z => (k : ℂ) * WallSpectrum.pinned ⟨[(1, L)]⟩ (z (p.ambientAxis 1)))
      (p.correction (realScaledMeasure c hc) w η k L 1 t) d' d' χ ℓ.toLinearMap := by
  intro L
  obtain ⟨⟨x, y⟩, rfl⟩ := (refinementExponents P Q).surjective t
  change ∀ X, (P.parabolicRefinementParameter Q x y X).re = 0 at ht
  obtain ⟨hx, hy⟩ := imaginary_components ht
  obtain ⟨A, hA⟩ := p.exists_pinned s.minimal hw (r := 1) (by norm_num) hu hi
    (realScaledMeasure c hc) L tests x
  apply p.match_scale hw ht hη hn (realScaledMeasure c hc) k L 1
  rw [ambientAxis, P.parabolicRefinementParameter_apply, map_zero, add_zero]
  intro z N hN
  exact p.real_integralComparison h hw hu hi hℓ d hd b a c hc ha hx hy hA s hN

set_option maxHeartbeats 1500000 in
/-- The complex split comparison at an imaginary ambient parameter for a prescribed volume. -/
theorem complex_wall_of_tests {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b})
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (ht : ∀ X, (t X).re = 0) (hη : w.ambient.MeasureLaw η) (hn : η ≠ 0) (k : ℂˣ)
    (tests : w.ReflectedTests σ (p.quotientMeasure (complexScaledMeasure c hc) w)
      ⟨[(1, (WallBlock.complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd]))))]⟩ (p.wallVector 2))
    (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ) :
    let L := (WallBlock.complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))
    w.ambient.IntegralComparison (P.refinementCoefficient Q σ) t η
      (fun z => (k : ℂ) * WallSpectrum.pinned ⟨[(1, L)]⟩ (z (p.ambientAxis 2)))
      (p.correction (complexScaledMeasure c hc) w η k L 2 t) d' d' χ ℓ.toLinearMap := by
  intro L
  obtain ⟨⟨x, y⟩, rfl⟩ := (refinementExponents P Q).surjective t
  change ∀ X, (P.parabolicRefinementParameter Q x y X).re = 0 at ht
  obtain ⟨hx, hy⟩ := imaginary_components ht
  obtain ⟨A, hA⟩ := p.exists_pinned s.minimal hw (r := 2) (by norm_num) hu hi
    (complexScaledMeasure c hc) L tests x
  apply p.match_scale hw ht hη hn (complexScaledMeasure c hc) k L 2
  rw [ambientAxis, P.parabolicRefinementParameter_apply, map_zero, add_zero]
  intro z N hN
  exact p.complex_integralComparison h hw hu hi hℓ d hd b a c hc ha hx hy hA s hN

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
