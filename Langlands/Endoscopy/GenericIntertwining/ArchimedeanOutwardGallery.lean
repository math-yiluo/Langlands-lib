import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOutwardTests

/-! # The Jacquet identity along outward galleries -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory WeylLift WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} {ℓ : σ.Space →L[ℂ] ℂ} {t : S.ComplexDual}
  [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {cells : CompactLabel S → JacquetCell U}

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

namespace WeylLift.CompactLabel.DirectionSystem

/-- Comparisons on one pair of labels per outward wall, with a scalar per ray. -/
def OutwardComparisons (A : DirectionSystem σ) (t : S.ComplexDual)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ω : Dual ℂ σ.Space)
    (weights : Dual ℝ S.splitPart → ℂ) : Prop :=
  ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (baseLabel S) → α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      (A.family l n).JacquetComparison (l.lift.parameter t) (weights α) (cells l) (cells n) χ ω

variable {A : DirectionSystem σ} {weights : Dual ℝ S.splitPart → ℂ}

theorem OutwardComparisons.gallery (h : A.OutwardComparisons t cells χ ω weights)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (ht : ∀ X, (t X).re = 0)
    {Ω : ∀ (l : CompactLabel S) x, Whittaker.functionals U χ (Ind l.pair (l.lift.act σ) x)}
    (e : ∀ l, EntireJacquet (cells l) χ (l.lift.act σ) ω (Ω l))
    (m : ∀ l n, (labeling S).pos l = (labeling S).pos n → TranslatedCells l n (cells l) (cells n))
    (j : CompactLabel S) :
    A.Compares t Ω (baseLabel S) j (∏ α ∈ (labeling S).crossings (baseLabel S) j, weights α) := by
  refine outward_induction (fun l n => A.Compares t Ω l n
    (∏ α ∈ (labeling S).crossings l n, weights α)) ?_ ?_ ?_ j
  · intro l n he F
    rw [(labeling S).crossings_empty l n he, Finset.prod_empty, one_mul]
    exact A.same_jacquet hu ht he (m l n he) (e l) (e n) F
  · intro X Y α hb hα hw hy
    rw [RootArrangement.Labeling.crossings_single hα hy, Finset.prod_singleton]
    obtain ⟨l,n,hl,hj,hc⟩ := h X Y α hb hα hw hy
    exact (compares_of_jacquetComparison ht e hc).of_same hu hi ht e m hl hj
  · intro l n q hb h₁ h₂ F
    rw [hb.crossings_prod, ← A.comp hu hi hb t ht,
      Representation.IntertwiningMap.comp_apply, mul_assoc, h₂, h₁]

theorem OutwardComparisons.atLabel [BorelSpace G] (h : A.OutwardComparisons t cells χ ℓ.toLinearMap weights)
    (hJ : CuspidalJacquetExistence.{u,v,b}) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (ht : ∀ X, (t X).re = 0) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    (hc : ∀ l, ∃ F, GenericCell F l.pair (cells l) χ)
    (m : ∀ l n, (labeling S).pos l = (labeling S).pos n → TranslatedCells l n (cells l) (cells n))
    (j : CompactLabel S) :
    (A.atLabel j).JacquetComparison t (∏ α ∈ (labeling S).crossings (baseLabel S) j, weights α)
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  choose Ω e hn using fun l => (hc l).choose_spec.family_of_minimal (σ := l.lift.act σ)
    hJ (minimal hp l) (l.lift.act_unitary hu) (l.lift.act_irreducible hi) (ℓ := ℓ) hℓ
  exact atLabel_comparison ((h.gallery hu hi ht e m j).jacquetComparison ht e hn)

end WeylLift.CompactLabel.DirectionSystem

variable [BorelSpace G] {D : RootSpectrum S} {a : ℝˣ}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}

set_option maxHeartbeats 1200000 in
theorem RootSpectrum.OutwardWalls.comparisons (s : D.OutwardWalls q B r σ cells χ ω)
    (k : Dual ℝ S.splitPart → ℂˣ) (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (A : Normalization (B.integral hr hi hu D.multiplier)) :
    (D.pinnedSystem k B hr hi hu A).OutwardComparisons t cells χ ω (D.splitWeight k q t) := by
  let E := D.pinnedSystem k B hr hi hu A
  intro X Y α hb hα hw hy
  obtain ⟨l,n,hl,hn,hs⟩ := s X Y α hb hα hw hy
  refine ⟨l,n,hl,hn,?_⟩
  have := B.finite r l.lift n.lift hr
  rw [hl] at hα hy
  rw [hn] at hy
  have hmul : directionMultiplier E.factor l n = fun x => E.factor α (l.lift.parameterEquiv.symm x) := by
    funext x
    rw [directionMultiplier, RootArrangement.Labeling.crossings_single hα hy, Finset.prod_singleton]
  have hN := E.integral l n
  rw [hmul] at hN
  have he : l.lift.parameter t (D.axisAt l α) = t (D.axis α) := by
    change t (l.lift.split (l.lift.split.symm (D.axis α))) = _
    rw [LinearEquiv.apply_symm_apply]
  have hc := hs.comparison h (t := l.lift.parameter t) (fun Z => ht (l.lift.split Z))
    (B.measureLaw r l.lift n.lift hr) (B.nonzero r l.lift n.lift hr) (k α) (N := E.family l n) hN
  rw [he] at hc
  exact hc

namespace OutwardCharts

/-- A single regular normalization works at every imaginary parameter where
    the spectrum is stable. -/
theorem family (C : OutwardCharts S cells χ a) (d : D.Detected σ a)
    (hp : S.IsMinimal) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : ℓ ≠ 0)
    (j : CompactLabel S) :
    ∃ N : j.lift.MeromorphicFamily σ 0,
      (d.realTrace j).splitData.RegularNormalization N ∧
      ∀ (_ : CuspidalJacquetExistence.{u,v,b}) (t : S.ComplexDual), (∀ X, (t X).re = 0) →
        D.StableAt (baseLabel S) j t → N.JacquetComparison t 1 (cells (baseLabel S)) (cells j) χ
          ℓ.toLinearMap := by
  let B : RootBases S := Classical.ofNonempty
  let V := D.unitBases B 1
  have hc : V.CartanPaired := D.cartanPaired_unitBases B 1
  have hℓ : ℓ.toLinearMap ≠ 0 := fun he => hn (ContinuousLinearMap.ext fun x => LinearMap.congr_fun he x)
  have p := C.weighted d ℓ
  have v := p.unitRays hi hu hℓ B one_ne_zero
  have w := p.walls hi hu hℓ V one_ne_zero
  have tests := w.wallTests one_ne_zero hi hu hn hp d.traceAxes v
  let A := D.pinnedSystemOfTests 1 V one_ne_zero hi hu hc d.traceAxes tests
  refine ⟨A.atLabel j,?_,?_⟩
  · change (A.atLabel j).ByIntegral (D.splitMeasure j) (D.groundProduct a _ _ j)
    rw [(d.realTrace j).groundProduct_eq]
    exact A.byIntegral_atLabel j
  · intro h t ht hs
    have c := w.comparisons 1 h ht one_ne_zero hi hu
      (D.system_of_tests V one_ne_zero hi hu hc d.traceAxes tests).normalization
    have e := c.atLabel h hu hi ht hn hp C.generic C.translations j
    have hq (α) (ha : α ∈ (labeling S).crossings (baseLabel S) j) :
        ((D.volumeScale V 1 α : ℝ) : ℂ) = ((1 : Dual ℝ S.splitPart → ℂˣ) α : ℂ) := by
      rw [w.scale_one one_ne_zero v (((labeling S).mem_crossings _ _).mp ha).1]
      simp
    rw [hs.splitWeight_one ht hq] at e
    exact e

end OutwardCharts
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
