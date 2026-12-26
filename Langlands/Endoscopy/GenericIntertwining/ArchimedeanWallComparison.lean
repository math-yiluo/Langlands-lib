import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMeasure

/-! # Whittaker comparisons independent of a choice of regular extension -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic _root_.MeasureTheory Set
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {w : WeylLift P Q} {x t : P.ComplexDual}
  {U : Subgroup G} {χ : U →* ℂˣ} {ω : Module.Dual ℂ σ.Space} {r : ℂ}

namespace MeromorphicFamily

variable {N J : w.MeromorphicFamily σ x}

section Integral

variable [MeasurableSpace w.domain] {μ : Measure w.domain} {c : P.ComplexDual → ℂ}

theorem ByIntegral.rebase (h : N.ByIntegral μ c) (y : P.ComplexDual) :
    (N.rebase y).ByIntegral μ c := by
  obtain ⟨V, hc, J, hJ, hn⟩ := h
  exact ⟨V, hc, J.rebase y, hJ.rebase y, hn.rebase y⟩

theorem FromIntegral.smul (h : J.FromIntegral μ) {q : ℝ≥0} (hq : 0 < q) :
    (J.scale (isMeromorphicOn_const ((q : ℝ) : ℂ))).FromIntegral (q • μ) := by
  intro ν hν hi F g
  have eq : {z | Integrable (w.weight z) (q • μ)} = {z | Integrable (w.weight z) μ} := by
    ext z
    exact integrable_smul_measure (ENNReal.coe_ne_zero.mpr hq.ne') ENNReal.coe_ne_top
  rw [eq] at hi
  obtain ⟨h₁,h₂⟩ := h ν hν.2 hi F g
  refine ⟨h₁.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, h₂]
  change (q : ℝ) • (J.op ν F).val g = _
  rw [← Complex.coe_smul]
  rfl

/-- Scale the quotient measure and the multiplier independently. -/
theorem ByIntegral.smul (h : N.ByIntegral μ c) {q : ℝ≥0} (hq : 0 < q) (k : ℂ) :
    (N.scale (isMeromorphicOn_const (k * ((q : ℝ) : ℂ)))).ByIntegral (q • μ)
      (fun z => k * c z) := by
  obtain ⟨V, hc, J, hJ, hn⟩ := h
  have hs := hn.scale_entire (isMeromorphicOn_const (k * ((q : ℝ) : ℂ)))
  refine ⟨_, (isMeromorphicOn_const k).mul hc, _, hJ.smul hq, hs.regular,
    hs.agrees.trans ?_⟩
  intro z _ F _
  simp only [scale, Pi.mul_apply, inPicture_smul, smul_smul]
  rw [mul_right_comm]

end Integral

variable [MeasurableSpace G] {a b : JacquetCell U}

theorem JacquetComparison.rebase (h : N.JacquetComparison t r a b χ ω) (y : P.ComplexDual) :
    (N.rebase y).JacquetComparison t r a b χ ω := by
  obtain ⟨Ω, Ω', e, e', H⟩ := h
  exact ⟨Ω, Ω', e, e', H.rebase y⟩

theorem JacquetComparison.of_scale {s : ℂ} (ht : N.RegularAt t)
    (h : (N.scale (isMeromorphicOn_const s)).JacquetComparison t r a b χ ω) :
    N.JacquetComparison t (r * s) a b χ ω := by
  obtain ⟨Ω, Ω', e, e', H⟩ := h
  refine ⟨Ω, Ω', e, e', ht, ?_⟩
  rw [mul_smul]
  exact H.equation

end MeromorphicFamily

variable [MeasurableSpace G] {a b : JacquetCell U}

/-- A Jacquet comparison at the specified value for any regular normalization
of this integral. Existence of such a family is separate. -/
def IntegralComparison (w : WeylLift P Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (t : P.ComplexDual) [MeasurableSpace w.domain] (μ : Measure w.domain)
    (c : P.ComplexDual → ℂ) (r : ℂ) (a b : JacquetCell U) (χ : U →* ℂˣ)
    (ω : Module.Dual ℂ σ.Space) : Prop :=
  ∀ {x} {N : w.MeromorphicFamily σ x}, N.ByIntegral μ c → N.JacquetComparison t r a b χ ω

theorem IntegralComparison.rescale [MeasurableSpace w.domain] {μ η : Measure w.domain}
    {c f : P.ComplexDual → ℂ} {q : ℝ≥0} {k : ℂ}
    (h : w.IntegralComparison σ t μ c r a b χ ω) (ht : ∀ X, (t X).re = 0)
    (hq : 0 < q) (hμ : μ = q • η) (hc : ∀ z, c z = k * f z) :
    w.IntegralComparison σ t η f (r * (k * ((q : ℝ) : ℂ))) a b χ ω := by
  intro x N hN
  have hs := hN.smul hq k
  rw [← hμ, ← funext hc] at hs
  exact (h hs).of_scale (hN.regular.at_imaginary ht)

namespace CompactLabel.DirectionSystem

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _

variable {D : DirectionSystem σ} {cells : CompactLabel P → JacquetCell U}
  {weights : Module.Dual ℝ P.splitPart → ℂ}

theorem wallComparisons_of_integrals
    (h : ∀ (X Y : P.splitPart) α, α ∈ (labeling P).pos (chamber X) →
      RootArrangement.Wall ((labeling P).pos (chamber X)) α →
      (labeling P).pos (chamber Y) = RootArrangement.cross ((labeling P).pos (chamber X)) α →
      ∃ l n : CompactLabel P, (labeling P).pos (chamber X) = (labeling P).pos l ∧
        (labeling P).pos (chamber Y) = (labeling P).pos n ∧
        (l.lift.ratio n.lift).IntegralComparison (l.lift.act σ) (l.lift.parameter t)
          (D.bases.quotient D.scale l.lift n.lift)
          (fun x => D.factor α (l.lift.parameterEquiv.symm x)) (weights α)
          (cells l) (cells n) χ ω) :
    D.WallComparisons t cells χ ω weights := by
  intro X Y α hα hw hy
  obtain ⟨l,n,hl,hn,he⟩ := h X Y α hα hw hy
  refine ⟨l,n,hl,hn,he ?_⟩
  rw [hl] at hα hy
  rw [hn] at hy
  have hmul : directionMultiplier D.factor l n = fun x => D.factor α (l.lift.parameterEquiv.symm x) := by
    funext x
    rw [directionMultiplier, RootArrangement.Labeling.crossings_single hα hy, Finset.prod_singleton]
  rw [← hmul]
  exact D.integral l n

end CompactLabel.DirectionSystem
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.GroupScheme.SplitExistence
  Langlands.HarmonicAnalysis _root_.MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

variable {Q S : ParabolicPair P.zeroLevi} [BorelSpace G]
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}
  {ℓ : σ.Space →L[ℂ] ℂ} {j d d' : JacquetCell U}

namespace SplitRadical

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier ArchimedeanFactors WeylLift

variable {w : WeylLift Q Q} [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.ambient.domain] [BorelSpace w.ambient.domain]
  {A : w.MeromorphicFamily σ x}

set_option maxHeartbeats 1000000 in
/-- The real split comparison for the original full Jacquet cell. -/
theorem real_integralComparison {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b})
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hA : A.ByIntegral (p.quotientMeasure (realScaledMeasure c hc) w)
      (p.pinnedMultiplier ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1))
    (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ) :
    w.ambient.IntegralComparison (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)
      (w.ambientMeasure (p.quotientMeasure (realScaledMeasure c hc) w))
      (refinementMultiplier P Q (p.pinnedMultiplier ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1))
      (((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt (x (p.wallVector 1)))
      d' d' χ ℓ.toLinearMap := by
  intro z N hN
  have he := p.real_minimal_comparison h hw hu hi hℓ d hd b a c hc ha hx hy hA
    (hN.rebase (P.parabolicRefinementParameter Q x y)) s
  exact (s.original_comparison he).rebase z

set_option maxHeartbeats 1000000 in
/-- The complex split comparison for the original full Jacquet cell. -/
theorem complex_integralComparison {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b})
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hA : A.ByIntegral (p.quotientMeasure (complexScaledMeasure c hc) w)
      (p.pinnedMultiplier ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2))
    (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ) :
    w.ambient.IntegralComparison (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)
      (w.ambientMeasure (p.quotientMeasure (complexScaledMeasure c hc) w))
      (refinementMultiplier P Q (p.pinnedMultiplier ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2))
      (((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt (x (p.wallVector 2)))
      d' d' χ ℓ.toLinearMap := by
  intro z N hN
  have he := p.complex_minimal_comparison h hw hu hi hℓ d hd b a c hc ha hx hy hA
    (hN.rebase (P.parabolicRefinementParameter Q x y)) s
  exact (s.original_comparison he).rebase z

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
