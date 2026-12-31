import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOutwardSpectrum

/-! # Two-sided line tests from outward split charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel RootFourier Module
open scoped NNReal _root_.Matrix

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
  {A C : Set G} {H : S.splitPart}

/-- Conjugation reverses the split ray and inverts the compact parameter. -/
theorem RayChart.turn {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} {η : Fˣ → ℂˣ}
    (h : RayChart ι A C H σ ω η) :
    RayChart (conjugate (ι sl2Weyl) ι) C A (-H) σ ω (fun x => η x⁻¹) := by
  have diag (x : Fˣ) : conjugate (ι sl2Weyl) ι (sl2Diag x) = ι (sl2Diag x⁻¹) :=
    RootImages.turn_diag ι.toMonoidHom x
  refine ⟨h.images.turn_images,?_,?_,?_⟩
  · intro k hk
    have hw : ι sl2Weyl ∈ R.maximalCompact := by
      apply h.compact
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem hw (h.compact k hk))
      (R.maximalCompact.inv_mem hw)
  · intro t
    have he : splitScale F (-t) = (splitScale F t)⁻¹ := by
      apply Units.ext
      simp [splitScale, Real.exp_neg, Units.val_inv_eq_inv_val]
    rw [diag,← he,h.diagonal,neg_smul,smul_neg]
  · intro x hx
    rw [diag]
    exact h.weight x⁻¹ (by simp [Units.val_inv_eq_inv_val,hx])

theorem SplitRay.turn {L : WallSpectrum} (h : SplitRay A C H σ ω L) :
    SplitRay C A (-H) σ ω L.dual := by
  cases h with
  | real d hd a c hc ha k =>
    have t := k.turn
    simp only [map_inv] at t
    exact .real d.inverse (by change -d.exponent = 0; rw [hd,neg_zero]) a c hc ha t
  | complex d hd a c hc ha k =>
    have t := k.turn
    simp only [map_inv] at t
    rw [← smul_neg] at t
    exact .complex d.inverse (by change -d.exponent = 0; rw [hd,neg_zero]) a c hc ha t

namespace RootSpectrum

variable {D : RootSpectrum S} {a : ℝˣ}

theorem Detected.traceAxes (h : D.Detected σ a) : D.TraceAxes := by
  intro α ha
  obtain ⟨_,p,_⟩ := h α ha
  obtain ⟨c,hc⟩ := p.axis.trace
  refine ⟨c,?_,hc⟩
  intro hz
  rw [hz,zero_smul] at hc
  exact D.nonzero α ha (hc.unique (H' := 0) (by intro X; rw [Submodule.coe_zero,
    traceForm_zero_left, LinearMap.zero_apply]))

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {B : RootBases S} {r : ℝ≥0}
  {q : Dual ℝ S.splitPart → ℝ≥0} {ℓ : σ.Space →L[ℂ] ℂ}

/-- Split steps with the quotient measures, directed away from the base chamber. -/
def OutwardWalls (D : RootSpectrum S) (q : Dual ℝ S.splitPart → ℝ≥0) (B : RootBases S) (r : ℝ≥0)
    (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup) (cells : CompactLabel S → JacquetCell U)
    (χ : U →* ℂˣ) (ω : Dual ℂ σ.Space) : Prop :=
  ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (baseLabel S) → α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      SplitWall R χ (l.lift.ratio n.lift) (l.lift.act σ) ω (cells l) (cells n)
        (B.quotient r l.lift n.lift) (D.blocks α) (D.axisAt l α) (q α)

theorem OutwardSteps.walls (s : D.OutwardSteps σ cells χ ω)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : ω ≠ 0) (B : RootBases S) (hr : r ≠ 0) :
    D.OutwardWalls (D.volumeScale B r) B r σ cells χ ω := by
  intro X Y α hb ha hw he
  obtain ⟨l,n,hl,hj,h⟩ := s X Y α hb ha hw he
  obtain ⟨k,hk⟩ := h.wall (l.lift.act_irreducible hi) (l.lift.act_unitary hu) hn
    (B.quotient r l.lift n.lift)
  refine ⟨l,n,hl,hj,?_⟩
  rw [hl] at ha
  rw [hl,hj] at he
  have hs : D.RealizedAt (fun _ => k) B r σ cells χ ω α := ⟨l,n,ha,he,hk⟩
  rw [hs.volumeScale_eq hr]
  exact hk

theorem OutwardWalls.realized (s : D.OutwardWalls q B r σ cells χ ω)
    {α : Dual ℝ S.splitPart} (hb : α ∈ (labeling S).pos (baseLabel S)) :
    D.RealizedAt q B r σ cells χ ω α := by
  obtain ⟨X,Y,ha,hw,he⟩ := exists_adjacent (((labeling S).chamber _).subset hb)
  obtain ⟨l,n,hl,hj,h⟩ := s X Y α hb ha hw he
  rw [hl] at ha
  rw [hl,hj] at he
  exact ⟨l,n,ha,he,h⟩

theorem OutwardWalls.splitRay (s : D.OutwardWalls q B r σ cells χ ω)
    {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    SplitRay (S.rayExp α) (S.rayExp (-α)) (D.axis α) σ ω (D.blocks α) := by
  by_cases h : α ∈ (labeling S).pos (baseLabel S)
  · exact (s.realized h).splitRay
  have hn := (s.realized ((((labeling S).chamber (baseLabel S)).neg_mem ha).mpr h)).splitRay.turn
  rwa [neg_neg,D.axis_neg _ ha,neg_neg,D.blocks_neg _ ha,WallSpectrum.dual_dual] at hn

theorem OutwardSteps.unitRays (s : D.OutwardSteps σ cells χ ω)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : ω ≠ 0) (B : RootBases S) (hr : r ≠ 0) :
    D.UnitRays (D.unitBases B r) r := by
  have hp (β : Dual ℝ S.splitPart) (hb : β ∈ (labeling S).pos (baseLabel S)) :=
    ((s.walls hi hu hn B.paired hr).realized hb).dilate_unit hr (D.lineDilation_pos B.paired r hb)
  intro α ha
  by_cases h : α ∈ (labeling S).pos (baseLabel S)
  · exact hp α h
  have hneg := hp (-α) ((((labeling S).chamber (baseLabel S)).neg_mem ha).mpr h)
  rw [neg_neg, D.blocks_neg _ ha, RootBases.VectorVolume.dual_iff] at hneg
  exact hneg.cartan (D.cartanPaired_unitBases B r)

theorem OutwardWalls.scale_one (s : D.OutwardWalls q B r σ cells χ ω) (hr : r ≠ 0)
    (h : D.UnitRays B r) {α : Dual ℝ S.splitPart} (hb : α ∈ (labeling S).pos (baseLabel S)) :
    q α = 1 :=
  ((s.realized hb).vectorVolume_iff hr).mp (h α (((labeling S).chamber _).subset hb))

set_option maxHeartbeats 1200000 in
theorem OutwardWalls.wallTests (s : D.OutwardWalls q B r σ cells χ ℓ.toLinearMap)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    (ht : D.TraceAxes) (h : D.UnitRays B r) : D.WallTests B r σ := by
  intro X Y α ha _ he
  let i := chamber X
  let j := chamber Y
  have hα := ((labeling S).chamber i).subset ha
  have ray := (s.splitRay hα).toChamber X Y ha he
  have hv := h.chamberVolumes X Y ha he
  obtain ⟨δ,hd,hδ⟩ := D.traceAxis ht i j ha he
  obtain ⟨hf,-⟩ := (labeling S).crossings_cross i j ha he
  have hlost : α ∉ (labeling S).pos j :=
    (((labeling S).mem_crossings i j).mp (by rw [hf]; exact Finset.mem_singleton_self _)).2
  exact ray.tests (ℓ := ℓ) hv rfl rfl hr (minimal hp i) (minimal hp j)
    (i.lift.act_irreducible hi) (i.lift.act_unitary hu) hℓ (D.axisAt_ne i hα)
    hd (inversions_nonempty (i := i) (j := j) ha hlost) hδ

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
