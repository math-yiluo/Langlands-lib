import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitScale

/-! # The gallery calculation from split inner data -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
open scoped NNReal

/-- The product of the grade corrections in a wall spectrum. -/
def ArchimedeanFactors.WallSpectrum.ratioAt (L : WallSpectrum) (z : ℂ) : ℂ :=
  (L.terms.map fun x => x.2.grade.ratioAt ((x.1.val : ℂ) * z)).prod

theorem ArchimedeanFactors.WallSpectrum.ratioAt_single (b : WallBlock) (z : ℂ) :
    WallSpectrum.ratioAt ⟨[(1,b)]⟩ z = b.grade.ratioAt z := by
  simp [WallSpectrum.ratioAt]

namespace SmoothModel

open WeylLift WeylLift.CompactLabel RootFourier

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

/-- A real or complex split description of a step, including the precise integration
measure and its relative scale. The only analytic tests are on the inner group. -/
inductive SplitWall (R : RealReductiveGroup 𝔸 G) (χ : U →* ℂˣ) :
    {S T : ParabolicPair R} → (w : WeylLift S T) →
    (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) → Module.Dual ℂ σ.Space →
    JacquetCell U → JacquetCell U → Measure w.domain → WallSpectrum → S.splitPart → ℝ≥0 → Prop where
  | real {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
      {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
      (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
      (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
      (tests : w.ReflectedTests σ (p.quotientMeasure (realScaledMeasure c hc) w)
        ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩ (p.wallVector 1))
      (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ)
      (η : Measure w.ambient.domain) :
      SplitWall R χ w.ambient (P.refinementCoefficient Q σ) ℓ.toLinearMap d' d' η
        ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩ (p.ambientAxis 1)
        (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure (realScaledMeasure c hc) w)) η)
  | complex {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
      {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
      (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
      (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
      (tests : w.ReflectedTests σ (p.quotientMeasure (complexScaledMeasure c hc) w)
        ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩ (p.wallVector 2))
      (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ)
      (η : Measure w.ambient.domain) :
      SplitWall R χ w.ambient (P.refinementCoefficient Q σ) ℓ.toLinearMap d' d' η
        ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩ (p.ambientAxis 2)
        (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure (complexScaledMeasure c hc) w)) η)

set_option maxHeartbeats 1500000 in
theorem SplitWall.comparison {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Module.Dual ℂ σ.Space}
    {a d : JacquetCell U} {η : Measure w.domain} [IsFiniteMeasureOnCompacts η]
    {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a d η L H q) (h : CuspidalJacquetExistence.{u,v,b})
    {t : P.ComplexDual} (ht : ∀ X, (t X).re = 0) (hη : w.MeasureLaw η) (hn : η ≠ 0) (k : ℂˣ) :
    w.IntegralComparison σ t η (fun z => (k : ℂ) * L.pinned (z H))
      (L.ratioAt (t H) * (((q : ℝ) : ℂ) / (k : ℂ))) a d χ ω := by
  cases s with
  | real p hw hu hi hℓ d hd b a c hc ha tests s η =>
    rw [WallSpectrum.ratioAt_single]
    intro z N hN
    exact p.real_wall_of_tests h hw hu hi hℓ d hd b a c hc ha ht hη hn k tests s hN
  | complex p hw hu hi hℓ d hd b a c hc ha tests s η =>
    rw [WallSpectrum.ratioAt_single]
    intro z N hN
    exact p.complex_wall_of_tests h hw hu hi hℓ d hd b a c hc ha ht hη hn k tests s hN

namespace RootSpectrum

variable (D : RootSpectrum S) (k : Module.Dual ℝ S.splitPart → ℂˣ)
  (q : Module.Dual ℝ S.splitPart → ℝ≥0) (B : RootBases S) (r : ℝ≥0)
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {t : S.ComplexDual}
  {cells : CompactLabel S → JacquetCell U} {ω : Module.Dual ℂ σ.Space}

/-- One split description for each oriented wall. The two labels can be chosen
independently of the representatives of the adjacent chambers. -/
def SplitWalls (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ω : Module.Dual ℂ σ.Space) : Prop :=
  ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      SplitWall R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
        (B.quotient r l.lift n.lift) (D.blocks α) (D.axisAt l α) (q α)

def splitWeight (t : S.ComplexDual) (α : Module.Dual ℝ S.splitPart) : ℂ :=
  (D.blocks α).ratioAt (t (D.axis α)) * (((q α : ℝ) : ℂ) / (k α : ℂ))

variable {D q B r}

set_option maxHeartbeats 1000000 in
theorem SplitWalls.comparisons (s : D.SplitWalls q B r σ cells χ ω)
    (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (A : Normalization (B.integral hr hi hu D.multiplier)) :
    (D.pinnedSystem k B hr hi hu A).WallComparisons t cells χ ω (D.splitWeight k q t) := by
  apply DirectionSystem.wallComparisons_of_integrals
  intro X Y α hα hw hy
  obtain ⟨l,n,hl,hn,hs⟩ := s X Y α hα hw hy
  refine ⟨l,n,hl,hn,?_⟩
  have := B.finite r l.lift n.lift hr
  have he : l.lift.parameter t (D.axisAt l α) = t (D.axis α) := by
    change t (l.lift.split (l.lift.split.symm (D.axis α))) = _
    rw [LinearEquiv.apply_symm_apply]
  intro z N hN
  have hc := hs.comparison h (t := l.lift.parameter t) (fun Z => ht (l.lift.split Z))
    (B.measureLaw r l.lift n.lift hr) (B.nonzero r l.lift n.lift hr) (k α) hN
  rw [he] at hc
  exact hc

set_option maxHeartbeats 1200000 in
/-- The gallery and the inner comparisons both start with unnormalized tests. -/
theorem SplitWalls.atLabel {ℓ : σ.Space →L[ℂ] ℂ}
    (s : D.SplitWalls q B r σ cells χ ℓ.toLinearMap)
    (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    (hc : B.CartanPaired) (ha : D.TraceAxes) (tests : D.WallTests B r σ)
    (hg : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ)
    (hm : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j))
    (j : CompactLabel S) :
    ((D.pinnedSystemOfTests k B hr hi hu hc ha tests).atLabel j).JacquetComparison t
      (∏ α ∈ (labeling S).crossings (baseLabel S) j, D.splitWeight k q t α)
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  have hwall := s.comparisons k h ht hr hi hu (D.system_of_tests B hr hi hu hc ha tests).normalization
  exact hwall.atLabel h hu hi ht hℓ hp hg hm j

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
