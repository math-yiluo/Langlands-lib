import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitAxes
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinementCone

/-! # Trace duality of the axes defined by split walls -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  ArchimedeanFactors _root_.MeasureTheory WeylLift WeylLift.CompactLabel Module
open scoped NNReal

open private refinement_orthogonal from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinementCone

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

/-- A ray sum is proportional to its direction as a covector. -/
theorem raySum_eq_smul (α : Dual ℝ S.splitPart) : ∃ d : ℝ, S.raySum α = d • α := by
  refine ⟨∑ β ∈ S.rayRoots α, (finrank ℝ (S.rootSpace β) : ℝ) * |β S.regularElement|, ?_⟩
  rw [ParabolicPair.raySum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain ⟨hr, he⟩ := (S.mem_rayRoots).mp hβ
  rw [← he, ParabolicPair.rootRay, smul_smul, mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr (S.isRoot_apply_regularElement_ne_zero hr)), mul_one]

namespace SplitRadical

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)

theorem rho_unique_root (hQ : Q.IsMinimal) (X : Q.splitPart) :
    2 * Q.rho X = (finrank ℝ (Q.rootSpace p.root) : ℝ) * p.root X := by
  have he : Q.positiveRoots_finite.toFinset = {p.root} := by
    ext β
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun h => (p.unique hQ h).symm, fun h => h.symm ▸ p.root_positive⟩
  rw [Q.rho_apply, he, Finset.sum_singleton]
  ring

theorem trace_ambientAxis (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) (r : ℝ) :
    ∃ c : ℝ, ∀ Z : (P.refinement Q).splitPart, traceForm (p.ambientAxis r : 𝔸) Z =
      c * ((P.refinement Q).rho Z - (P.refinement Q).rho (w.ambient.split.symm Z)) := by
  obtain ⟨A, hA, d, _, he⟩ := p.positive.choose_spec.2
  change Q.IsTraceDual p.root A at hA
  have : Nontrivial (Q.rootSpace p.root) := Submodule.nontrivial_iff_ne_bot.mpr p.root_positive.1.2
  have hn : (finrank ℝ (Q.rootSpace p.root) : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  refine ⟨r⁻¹ * d / finrank ℝ (Q.rootSpace p.root), fun Z => ?_⟩
  obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective Z
  have hs := p.rho_split hw (w.split.symm X)
  rw [LinearEquiv.apply_symm_apply] at hs
  have hρ : (P.refinement Q).rho (P.refinementSplitEquiv Q (X,Y)) -
      (P.refinement Q).rho (w.ambient.split.symm (P.refinementSplitEquiv Q (X,Y))) =
      (finrank ℝ (Q.rootSpace p.root) : ℝ) * p.root X := by
    have ht : w.ambient.split.symm (P.refinementSplitEquiv Q (X,Y)) =
        P.refinementSplitEquiv Q (w.split.symm X,Y) := by
      change P.refinementSplitEquiv Q ((w.split.symm.prodCongr (LinearEquiv.refl ℝ _))
        ((P.refinementSplitEquiv Q).symm (P.refinementSplitEquiv Q _))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [ht, P.rho_refinement, P.rho_refinement, ← p.rho_unique_root hQ]
    linarith
  rw [hρ, ambientAxis, P.coe_refinementSplitEquiv, Submodule.coe_zero, add_zero,
    P.coe_refinementSplitEquiv, traceForm_add_right, refinement_orthogonal P Q, add_zero,
    wallVector, he, Submodule.coe_smul, Submodule.coe_smul, traceForm_smul_left,
    traceForm_smul_left, hA]
  field_simp

end SplitRadical

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 800000 in
theorem SplitWall.trace {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a d : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a d η L H q) :
    ∃ c : ℝ, ∀ X : P.splitPart, traceForm (H : 𝔸) X = c * w.rhoDifference X := by
  simp only [rhoDifference_apply]
  cases s with
  | real p hw hu hi hℓ d hd b a c hc ha tests s η => exact p.trace_ambientAxis s.minimal hw 1
  | complex p hw hu hi hℓ d hd b a c hc ha tests s η => exact p.trace_ambientAxis s.minimal hw 2

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space} {ℓ : σ.Space →L[ℂ] ℂ}

/-- A single split chart realizing the data of a direction, in some pair of adjacent chambers. -/
def RealizedAt (D : RootSpectrum S) (q : Dual ℝ S.splitPart → ℝ≥0) (B : RootBases S) (r : ℝ≥0)
    (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) (cells : CompactLabel S → JacquetCell U)
    (χ : U →* ℂˣ) (ω : Dual ℂ σ.Space) (α : Dual ℝ S.splitPart) : Prop :=
  ∃ l n : CompactLabel S, α ∈ l.lift.positiveDirections ∧
      n.lift.positiveDirections = RootArrangement.cross l.lift.positiveDirections α ∧
      SplitWall R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
        (B.quotient r l.lift n.lift) (D.blocks α) (D.axisAt l α) (q α)

/-- Every direction is represented by a split step on some pair of labels. -/
theorem SplitWalls.exists_wall (s : D.SplitWalls q B r σ cells χ ω)
    {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    D.RealizedAt q B r σ cells χ ω α := by
  classical
  obtain ⟨i, j, hα⟩ := exists_crossing ha
  suffices h : ∃ X Y : S.splitPart, α ∈ (labeling S).pos (chamber X) ∧
      RootArrangement.Wall ((labeling S).pos (chamber X)) α ∧
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α by
    obtain ⟨X,Y,hx,hw,hy⟩ := h
    obtain ⟨l,n,hl,hn,hs⟩ := s X Y α hx hw hy
    rw [hl] at hx
    rw [hl,hn] at hy
    exact ⟨l,n,hx,hy,hs⟩
  refine CompactLabel.induction (fun l n => α ∈ (labeling S).crossings l n →
    ∃ X Y : S.splitPart, α ∈ (labeling S).pos (chamber X) ∧
      RootArrangement.Wall ((labeling S).pos (chamber X)) α ∧
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α)
      ?_ ?_ ?_ i j hα
  · intro l n h
    simp [(labeling S).crossings_empty l n h]
  · rintro X Y ⟨β,hb,hw,hy⟩ h
    rw [RootArrangement.Labeling.crossings_single hb hy, Finset.mem_singleton] at h
    exact h.symm ▸ ⟨X,Y,hb,hw,hy⟩
  · intro l m n ht h₁ h₂ h
    rw [ht.crossings_union, Finset.mem_union] at h
    exact h.elim h₁ h₂

set_option maxHeartbeats 800000 in
theorem SplitWalls.traceAxes (s : D.SplitWalls q B r σ cells χ ω) : D.TraceAxes := by
  intro α ha
  obtain ⟨l,n,hl,hn,h⟩ := s.exists_wall ha
  obtain ⟨c,hc⟩ := h.trace
  obtain ⟨d,hd⟩ := raySum_eq_smul α
  have ht : S.IsTraceDual ((c * d) • α) (D.axis α) := by
    intro X
    have he := hc (l.lift.split.symm X)
    have eq : (l.lift.ratio n.lift).split.symm (l.lift.split.symm X) = n.lift.split.symm X := by
      change n.lift.split.symm (l.lift.split (l.lift.split.symm X)) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [rhoDifference_apply, eq, ← l.lift.raySum_cross n.lift hl hn, hd, axisAt, l.lift.split_symm_eq_ad,
      R.traceForm_ad, ← l.lift.split_eq_ad, LinearEquiv.apply_symm_apply] at he
    rw [he, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  refine ⟨c*d, ?_, ht⟩
  intro hz
  rw [hz, zero_smul] at ht
  exact D.nonzero α ha (ht.unique (H' := 0) (by intro X; rw [Submodule.coe_zero,
    traceForm_zero_left, LinearMap.zero_apply]))

theorem SplitWalls.presentation (s : D.SplitWalls q B r σ cells χ ℓ.toLinearMap)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    (hc : B.CartanPaired) (tests : D.WallTests B r σ)
    (hg : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ)
    (hm : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)) :
    D.SplitPresentation q B r σ cells χ ℓ :=
  ⟨hr, hi, hu, hℓ, hp, hc, s.traceAxes, tests, s, hg, hm⟩

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
