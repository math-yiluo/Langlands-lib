import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitConstruction

/-! # Geometric inputs for a split minimal gallery -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel RootFourier Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

private theorem inner_data {Q : ParabolicPair P.zeroLevi}
    {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
    (hi : (P.refinementCoefficient Q σ).IsIrreducible)
    (hu : (P.refinementCoefficient Q σ).IsUnitary) : σ.IsIrreducible ∧ σ.IsUnitary := by
  constructor
  · refine ⟨hi.1, fun W hc hs => hi.2 W hc ?_⟩
    exact fun m => hs ((P.refinementZeroLeviEquiv Q).symm m)
  · intro g
    obtain ⟨m, rfl⟩ := (P.refinementZeroLeviEquiv Q).symm.surjective g
    exact hu m

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

/-- A split refinement with its Weyl element, compact weight, character scale and cells.
Neither an intertwining integral nor a product identity is part of the chart. -/
inductive SplitWallChart (R : RealReductiveGroup 𝔸 G) (χ : U →* ℂˣ) :
    {S T : ParabolicPair R} → WeylLift S T →
    (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) → Dual ℂ σ.Space →
    JacquetCell U → JacquetCell U → WallSpectrum → S.splitPart → Prop where
  | real {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
      {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
      (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
      (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ) :
      SplitWallChart R χ w.ambient (P.refinementCoefficient Q σ) ℓ.toLinearMap d' d'
        ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩ (p.ambientAxis 1)
  | complex {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
      {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
      {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
      (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
      (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
      (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
      (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ) :
      SplitWallChart R χ w.ambient (P.refinementCoefficient Q σ) ℓ.toLinearMap d' d'
        ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩ (p.ambientAxis 2)

variable {w : WeylLift S T} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} {ℓ : σ.Space →L[ℂ] ℂ} {i j : JacquetCell U} {L : WallSpectrum}
  {H : S.splitPart}

theorem SplitWall.chart {η : Measure w.domain} {q : ℝ≥0} (s : SplitWall R χ w σ ω i j η L H q) :
    SplitWallChart R χ w σ ω i j L H := by
  cases s with
  | real p hw _ _ _ d hd b a c hc ha _ h _ => exact .real p hw d hd b a c hc ha h
  | complex p hw _ _ _ d hd b a c hc ha _ h _ => exact .complex p hw d hd b a c hc ha h

set_option maxHeartbeats 1000000 in
theorem SplitWallChart.wall (s : SplitWallChart R χ w σ ω i j L H) (hi : σ.IsIrreducible)
    (hu : σ.IsUnitary) (hn : ω ≠ 0) (η : Measure w.domain) :
    ∃ q, SplitWall R χ w σ ω i j η L H q := by
  cases s with
  | real p hw d hd b a c hc ha h =>
    obtain ⟨hi', hu'⟩ := inner_data hi hu
    exact ⟨_, SplitWall.real_of_chart p hw hu' hi' (fun e => hn (congrArg ContinuousLinearMap.toLinearMap e))
      d hd b a c hc ha h η⟩
  | complex p hw d hd b a c hc ha h =>
    obtain ⟨hi', hu'⟩ := inner_data hi hu
    exact ⟨_, SplitWall.complex_of_chart p hw hu' hi' (fun e => hn (congrArg ContinuousLinearMap.toLinearMap e))
      d hd b a c hc ha h η⟩

namespace RootSpectrum

/-- Minimal cell data and split charts for a choice of labels across each wall. -/
structure SplitGeometry (D : RootSpectrum S) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ω : Dual ℂ σ.Space) : Prop where
  minimal : S.IsMinimal
  generic : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ
  translations : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)
  steps : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      SplitWallChart R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
        (D.blocks α) (D.axisAt l α)

variable {D : RootSpectrum S} {cells : CompactLabel S → JacquetCell U}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}

theorem SplitPresentation.geometry (p : D.SplitPresentation q B r σ cells χ ℓ) :
    D.SplitGeometry σ cells χ ℓ.toLinearMap := by
  refine ⟨p.minimal, p.generic, p.translations, ?_⟩
  intro X Y α ha hw he
  obtain ⟨l,n,hl,hn,h⟩ := p.walls X Y α ha hw he
  exact ⟨l,n,hl,hn,h.chart⟩

theorem SplitGeometry.charts (s : D.SplitGeometry σ cells χ ω) (hi : σ.IsIrreducible)
    (hu : σ.IsUnitary) (hn : ω ≠ 0) : D.SplitCharts σ cells χ ω := by
  intro X Y α ha hw he
  obtain ⟨l,n,hl,hj,h⟩ := s.steps X Y α ha hw he
  let B : RootBases S := Classical.ofNonempty
  exact ⟨l,n,hl,hj,_,h.wall (l.lift.act_irreducible hi) (l.lift.act_unitary hu) hn
    (B.quotient 1 l.lift n.lift)⟩

theorem SplitGeometry.presentation (s : D.SplitGeometry σ cells χ ℓ.toLinearMap)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : ℓ ≠ 0) (B : RootBases S) (hr : r ≠ 0) :
    D.SplitPresentation (D.volumeScale (D.unitBases B r) r) (D.unitBases B r) r σ cells χ ℓ := by
  have h : ℓ.toLinearMap ≠ 0 := fun he => hn (ContinuousLinearMap.ext fun x => LinearMap.congr_fun he x)
  exact (s.charts hi hu h).unitPresentation B hr hi hu hn s.minimal s.generic s.translations

theorem splitGeometry_iff (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : ℓ ≠ 0) :
    D.SplitGeometry σ cells χ ℓ.toLinearMap ↔
      ∃ q B r, D.SplitPresentation q B r σ cells χ ℓ := by
  refine ⟨fun s => ?_, ?_⟩
  · exact ⟨_, _, _, s.presentation hi hu hn Classical.ofNonempty one_ne_zero⟩
  · rintro ⟨_, _, _, p⟩
    exact p.geometry

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
