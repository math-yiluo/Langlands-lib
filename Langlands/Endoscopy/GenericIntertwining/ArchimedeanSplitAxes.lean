import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRaySum
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitApplication
import Langlands.Representation.RealReductive.ParabolicRefinementStructureProof

/-! # Axis normalization from split wall coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel RootFourier
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

/-- Difference of half-sums with both covectors expressed on the source split space. -/
def WeylLift.rhoDifference (w : WeylLift P T) : Module.Dual ℝ P.splitPart :=
  P.rho - T.rho.comp w.split.symm.toLinearMap

theorem WeylLift.rhoDifference_apply (w : WeylLift P T) (X : P.splitPart) :
    w.rhoDifference X = P.rho X - T.rho (w.split.symm X) := rfl

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

theorem SplitRadical.rho_ambientAxis {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
    {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F]
    {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
    (μ : AdditiveHaarMeasure F) {r : ℝ} (hr : (Module.finrank ℝ F : ℝ) = r) :
    (P.refinement Q).rho (p.ambientAxis r) -
      (P.refinement Q).rho (w.ambient.split.symm (p.ambientAxis r)) = 2 := by
  have he : w.ambient.split.symm (p.ambientAxis r) =
      P.refinementSplitEquiv Q (w.split.symm (p.wallVector r), 0) := by
    change P.refinementSplitEquiv Q ((w.split.symm.prodCongr (LinearEquiv.refl ℝ _))
      ((P.refinementSplitEquiv Q).symm (P.refinementSplitEquiv Q _))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [he, ambientAxis, P.rho_refinement_left, P.rho_refinement_left]
  have hs := p.rho_split hw (w.split.symm (p.wallVector r))
  rw [LinearEquiv.apply_symm_apply] at hs
  have h : Q.rho (p.wallVector r) = 1 := by
    have hn : r ≠ 0 := by rw [← hr]; exact_mod_cast (Module.finrank_pos (R := ℝ) (M := F)).ne'
    rw [wallVector, map_smul, smul_eq_mul, p.rho μ, hr, inv_mul_cancel₀ hn]
  linarith

set_option maxHeartbeats 800000 in
theorem SplitWall.rho {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Module.Dual ℂ σ.Space}
    {a d : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a d η L H q) : w.rhoDifference H = 2 := by
  rw [rhoDifference_apply]
  cases s with
  | real p hw hu hi hℓ d hd b a c hc ha tests s η =>
    exact p.rho_ambientAxis hw (realScaledMeasure c hc) (by simp)
  | complex p hw hu hi hℓ d hd b a c hc ha tests s η =>
    exact p.rho_ambientAxis hw (complexScaledMeasure c hc) (by simp [Complex.finrank_real_complex])

omit [MeasurableSpace G] [BorelSpace G] in
/-- Both orientations of each root line occur among gallery crossings. -/
theorem WeylLift.exists_crossing {α : Module.Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    ∃ i j : CompactLabel S, α ∈ (labeling S).crossings i j := by
  let i := baseLabel S
  obtain ⟨f, hf, hi⟩ := (labeling S).chamber i
  let U := {β | β ∈ S.rootDirections.roots ∧ 0 < (-f) β}
  have hc : S.rootDirections.Chamber U := ⟨-f, fun β hb => neg_ne_zero.mpr (hf β hb), fun _ => Iff.rfl⟩
  obtain ⟨X, hx⟩ := exists_chamberLift hc
  change (labeling S).pos (chamber X) = U at hx
  have hj : α ∈ (labeling S).pos (chamber X) ↔ f α < 0 := by
    rw [hx]; simp [U, ha]
  rcases lt_or_gt_of_ne (hf α ha) with h | h
  · exact ⟨chamber X, i, ((labeling S).mem_crossings _ _).mpr
      ⟨hj.mpr h, fun e => h.not_gt ((hi α).mp e).2⟩⟩
  · exact ⟨i, chamber X, ((labeling S).mem_crossings _ _).mpr
      ⟨(hi α).mpr ⟨ha, h⟩, fun e => h.not_gt (hj.mp e)⟩⟩

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Module.Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Module.Dual ℂ σ.Space} {ℓ : σ.Space →L[ℂ] ℂ}

set_option maxHeartbeats 800000 in
theorem SplitWalls.normalizedAxes (s : D.SplitWalls q B r σ cells χ ω) : D.NormalizedAxes := by
  classical
  intro α ha
  obtain ⟨i, j, hα⟩ := exists_crossing ha
  suffices h : ∀ β ∈ (labeling S).crossings i j, S.raySum β (D.axis β) = 2 from h α hα
  refine CompactLabel.induction (fun l n => ∀ β ∈ (labeling S).crossings l n,
    S.raySum β (D.axis β) = 2) ?_ ?_ ?_ i j
  · intro l n h
    simp [(labeling S).crossings_empty l n h]
  · rintro X Y ⟨β, hb, hw, hy⟩ γ hγ
    rw [RootArrangement.Labeling.crossings_single hb hy, Finset.mem_singleton] at hγ
    subst γ
    obtain ⟨l, n, hl, hn, h⟩ := s X Y β hb hw hy
    rw [hl] at hb
    rw [hl, hn] at hy
    rw [l.lift.raySum_cross n.lift hb hy]
    have he := h.rho
    rw [rhoDifference_apply, ← D.axisAt_transport l n β, LinearEquiv.symm_apply_apply,
      D.axisAt_transport] at he
    exact he
  · intro l m n ht h₁ h₂ β hb
    rw [ht.crossings_union, Finset.mem_union] at hb
    exact hb.elim (h₁ β) (h₂ β)

theorem SplitPresentation.stable_of_self (p : D.SplitPresentation q B r σ cells χ ℓ)
    (a : WeylLift S S) (hc : a.rep ∈ R.maximalCompact) {t : S.ComplexDual}
    (ht : a.parameter t = t) (hg : D.GradedTransport (S.mapDirection S a.split)) :
    D.StableAt (baseLabel S) ⟨S,a,hc⟩ t :=
  stable_of_normalized p.walls.normalizedAxes p.axes a hc ht hg

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
