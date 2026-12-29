import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConeSpectrum

/-! # Descent of the unnormalized gallery product from one scalar comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RefinementComparison

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift WeylLift.CompactLabel
open _root_.MeasureTheory Filter Module
open scoped _root_.Topology NNReal

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {w : WeylLift P Q}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {c : WeylLift T (P.refinement A)} {d' : WeylLift T (Q.refinement B)}
  {hc : c.rep ∈ R.maximalCompact} {hd' : d'.rep ∈ R.maximalCompact}
  {E : RootSpectrum T} {H : P.splitPart} {α : Dual ℝ P.splitPart}
  {x : A.ComplexDual} {p : ℂ → P.ComplexDual}

/-- The parameter on the reference component for a fixed inner exponent. -/
def galleryCurve (c : WeylLift T (P.refinement A)) (x : A.ComplexDual)
    (p : ℂ → P.ComplexDual) (z : ℂ) : T.ComplexDual :=
  c.parameterEquiv.symm (P.parabolicRefinementParameter A x (p z))

theorem galleryCurve_parameter : (fun z => c.parameter (galleryCurve c x p z)) =
    (fun z => P.parabolicRefinementParameter A x (p z)) :=
  funext fun _ => c.parameterEquiv.apply_symm_apply _

set_option maxHeartbeats 1000000 in
/-- A crossed axis has a nonzero outer component parallel to the wall direction. -/
theorem crossing_axis (ht : E.TraceAxes) (hr : W = c.ratio d') (hW : W.rep = w.rep)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (hd : P.IsTraceDual α H) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    {γ : Dual ℝ T.splitPart} (hγ : γ ∈ (labeling T).crossings ⟨_, c, hc⟩ ⟨_, d', hd'⟩) :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ X : A.splitPart,
      c.split.symm (E.axis γ) = P.refinementSplitEquiv A (X, a • H) := by
  let i : CompactLabel T := ⟨_, c, hc⟩
  let j : CompactLabel T := ⟨_, d', hd'⟩
  obtain ⟨hi, hj⟩ := ((labeling T).mem_crossings i j).mp hγ
  obtain ⟨k, hk, ht'⟩ := ht γ (((labeling T).chamber i).subset hi)
  obtain ⟨β, hβ, rfl⟩ := ((labeling T).chamber i).subset hi
  have hinv : c.split.dualMap β ∈ W.inversions := by
    rw [hr]
    refine ⟨⟨c.inverseLift.isRoot_split hβ, (c.mem_positiveDirections hβ).mp hi⟩, ?_⟩
    change β (c.split (c.split.symm (d'.split (Q.refinement B).regularElement))) < 0
    rw [c.split.apply_symm_apply]
    exact ((Q.refinement B).isRoot_apply_regularElement_ne_zero
      (d'.inverseLift.isRoot_split hβ)).lt_or_gt.resolve_right
      (fun h => hj ((d'.mem_positiveDirections hβ).mpr h))
  have houter := refinement_inversion hW hinner hinv
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hl _ houter)
  have hs' : s ≠ 0 := by
    intro h
    exact houter.1.1.1 (by rw [← hs, h, zero_smul])
  let t := k * |β T.regularElement|⁻¹
  have htne : t ≠ 0 := mul_ne_zero hk (T.rootRay_factor_pos hβ).ne'
  obtain ⟨X, hX⟩ := (P.refinement A).exists_isTraceDual_of_linearForm (c.split.dualMap β)
  have haxis : c.split.symm (E.axis (T.rootRay β)) = t • X := by
    apply (c.inverseLift.traceDual_split ht').unique
    have h : (P.refinement A).splitTraceForm X = c.split.dualMap β := LinearMap.ext hX
    intro Y
    change _ = c.split.dualMap (k • T.rootRay β) Y
    rw [← (P.refinement A).splitTraceForm_apply, map_smul, h, ParabolicPair.rootRay, smul_smul, map_smul]
  obtain ⟨⟨U,V⟩, rfl⟩ := (P.refinementSplitEquiv A).surjective X
  have hV := (P.refinement_traceDual A hX).2
  rw [← hs] at hV
  have h : P.IsTraceDual (s • α) (s • H) := by
    have h' : P.splitTraceForm H = α := LinearMap.ext hd
    intro Y
    rw [← P.splitTraceForm_apply, map_smul, h']
  refine ⟨t * s, mul_ne_zero htne hs', t • U, ?_⟩
  rw [haxis, hV.unique h, ← map_smul, ← smul_smul t s H]
  rfl

theorem galleryDensity_eq (ht : E.TraceAxes) (hr : W = c.ratio d') (hW : W.rep = w.rep)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hp : ∀ z, p z H = z) :
    E.galleryDensity ⟨_, c, hc⟩ ⟨_, d', hd'⟩ (galleryCurve c x p) =
      E.galleryDensity ⟨_, c, hc⟩ ⟨_, d', hd'⟩ (galleryCurve c x (P.wallLine H 0)) := by
  have hn : H ≠ 0 := by
    intro h
    apply hα.1.1
    ext Y
    rw [← hd Y, h, Submodule.coe_zero]
    simp [traceForm]
  apply Finset.prod_congr rfl
  intro γ hγ
  obtain ⟨a, -, X, hX⟩ := crossing_axis ht hr hW hinner hd hl hγ
  funext z
  apply congrArg (E.blocks γ).density
  change P.parabolicRefinementParameter A x (p z) (c.split.symm (E.axis γ)) =
    P.parabolicRefinementParameter A x (P.wallLine H 0 z) (c.split.symm (E.axis γ))
  have he : P.wallLine H 0 z H = z := P.wallLine_rightInverse hn 0 z
  rw [hX, P.parabolicRefinementParameter_apply, P.parabolicRefinementParameter_apply,
    map_smul, map_smul, hp, he]

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {M : RootBases T} {k : ℝ≥0} {D : WallSpectrum}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,d} T.zeroLeviSubgroup}

set_option maxHeartbeats 1400000 in
theorem RefinedDensity.ofGallery (tests : E.WallTests M k δ) (ht : E.TraceAxes)
    (hk : k ≠ 0) (hu : δ.IsUnitary) (hi : δ.IsIrreducible) (hδ : c.act δ = P.refinementCoefficient A τ)
    (hr : W = c.ratio d') (hW : W.rep = w.rep)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hf : E.galleryDensity ⟨_, c, hc⟩ ⟨_, d', hd'⟩ (galleryCurve c x (P.wallLine H 0)) =ᶠ[𝓝[≠] 0] D.density) :
    RefinedDensity W τ x (M.rootVolume k d' W) (M.rootVolume k c W.inverseLift) D H := by
  intro p hp
  let i : CompactLabel T := ⟨_, c, hc⟩
  let j : CompactLabel T := ⟨_, d', hd'⟩
  have hs := galleryCurve_parameter (c := c) (x := x) (p := p)
  have hpos : (i.lift.ratio j.lift).PositiveSlope (fun z => i.lift.parameter (galleryCurve c x p z)) := by
    change (c.ratio d').PositiveSlope (fun z => c.parameter (galleryCurve c x p z))
    rw [← hr, hs]
    exact (PositiveSlope.wall hα hd hl hp).refinement hW hinner x
  have h := (tests.gallery ht hk hu hi hpos).natural hr
  have hs' := congrArg (fun q : ℂ → (P.refinement A).ComplexDual => fun z => W.parameter (q z)) hs
  rw [hδ, hs, show (fun z => W.parameter (c.parameter (galleryCurve c x p z))) = _ from hs'] at h
  refine ⟨_, h, ?_⟩
  rw [galleryDensity_eq ht hr hW hinner hα hd hl hp]
  exact hf

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RefinementComparison
