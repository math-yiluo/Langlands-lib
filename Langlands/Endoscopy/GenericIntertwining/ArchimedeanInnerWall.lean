import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComparison

/-! # Inner split normalizations from unnormalized tests for compact representatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.Analysis.Meromorphic ArchimedeanFactors Wall _root_.MeasureTheory Set
open scoped _root_.Topology Pointwise Manifold

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

namespace WeylLift

variable {w : WeylLift P Q} [MeasurableSpace w.domain] {μ : Measure w.domain}
  {H : P.splitPart} {D : WallSpectrum}

/-- Unnormalized tests on one common line for a representative that need not be the identity. -/
def ReflectedTests (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    [MeasurableSpace w.domain] (μ : Measure w.domain) (D : WallSpectrum) (H : P.splitPart) : Prop :=
  let _ : MeasurableSpace w.inverseLift.domain := borel _
  ∃ (η : Measure w.inverseLift.domain) (A : w.Continuation σ μ)
    (B : w.inverseLift.Continuation (w.act σ) η) (p : ℂ → P.ComplexDual),
    LineTests A B D H p ∧ ∃ a : ℂ, ∀ᶠ z in 𝓝[≠] a,
      ReflectedPairing (fun t => A.value (p t)) (fun t => w.returning (B.value (w.parameter (p t)))) z

/-- Switch from the forward wall product to the pinned product on the same integral. -/
theorem Continuation.exists_pinned (A : w.Continuation σ μ) (hH : H ≠ 0) (hu : σ.IsUnitary)
    (hf : w.HeightAlong H) {U : ∀ t, w.Operator σ t}
    (hU : Regularizes (P.wallEval H) (fun t => D.forward (t H) • A.saturatedValue hu hf t) U)
    (x : P.ComplexDual) :
    ∃ N : w.MeromorphicFamily σ x, N.ByIntegral μ (fun t => D.pinned (t H)) := by
  have he : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual)
      (fun t : P.ComplexDual => D.shiftedEpsilon (t H)) univ := by
    have e : {t : P.ComplexDual | AnalyticAt ℂ D.shiftedEpsilon (t H)} = univ :=
      eq_univ_of_forall fun t => D.shiftedEpsilon_entire.analyticAt (t H)
    rw [← e]
    exact P.wallEval_meromorphic (fun z => (D.shiftedEpsilon_entire.analyticAt z).meromorphicAt) hH
  have ha := A.normalizedBy_wall hH D.forward_meromorphic hu hf hU x
  have hm : (fun t : P.ComplexDual => D.pinned (t H)) =
      (fun t : P.ComplexDual => D.shiftedEpsilon (t H)) * (fun t => D.forward (t H)) :=
    funext fun t => (D.shiftedEpsilon_mul_forward (t H)).symm
  rw [hm]
  exact ⟨_, _, _, _, A.family_fromIntegral x, ha.scale_entire he⟩

set_option maxHeartbeats 1200000 in
/-- The reflected germ and the two product tests yield a family regular on the imaginary axis. -/
theorem ReflectedTests.exists_pinned (h : w.ReflectedTests σ μ D H)
    (hk : w.rep ∈ R.maximalCompact) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hH : H ≠ 0)
    (hf : w.HeightAlong H) (hb : w.inverseLift.HeightAlong (w.split.symm H)) (x : P.ComplexDual) :
    ∃ N : w.MeromorphicFamily σ x, N.ByIntegral μ (fun t => D.pinned (t H)) := by
  let _ : MeasurableSpace w.inverseLift.domain := borel _
  obtain ⟨η, A, B, p, tests, z, hz⟩ := h
  have hA := A.curveRegularity hu tests.line.forward
  have hB := w.curveRegularity_returning B hu tests.line.backward
  have hadj := fun (a : ℂ) (ha : a.re = 0) => adjointAlong_of_reflected ha hA.1 hB.1 hz
    (hA.2.1 a) (hB.2.1 a)
  have hpr := tests.plancherel hk hu (P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _ hi hu)
  have hj := A.saturatedValue_along hu hf tests.line.forward (P.wallEval H) id
    (fun ν => tests.line.eval (ν H))
  have hb' := w.along_returning B hu tests.line.backward hb tests.line.eval
  obtain ⟨U, _, hU, _⟩ := regularize_arthur hu (fun g => hu (w.levi g))
    tests.line.forward.1.continuous tests.line.backward.1.continuous
    (P.wallDirection H) (P.wallEval_direction hH) continuous_id w.parameterEquiv.continuous
    (fun a _ => hA.2.2 a) (fun a _ => hB.2.2 a) hadj hpr hj hb'
  exact A.exists_pinned hH hu hf hU x

end WeylLift

namespace SplitRadical

variable {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P)
  {w : WeylLift P P} {r : ℝ}

/-- The inverse lift has the required height direction even though its representative
is the inverse of the chosen split representative. -/
theorem reverse_heightAlong (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (hr : 0 < r) :
    w.inverseLift.HeightAlong (w.split.symm (p.wallVector r)) := by
  obtain ⟨α, hα, H, hH, s, hs, he⟩ := p.positive
  have hk : w.inverseLift.rep ∈ R.maximalCompact := by
    change w.rep⁻¹ ∈ R.maximalCompact
    rw [← hw]
    exact R.maximalCompact.inv_mem p.compact_weyl
  have hm : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α := by
    intro β hβ
    rw [← p.unique hP hβ.1, p.unique hP hα]
    exact Submodule.mem_span_singleton_self _
  intro z
  rw [wallVector, he, map_smul, map_smul,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')),
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs.ne')]
  exact w.reverse_height_mem_span w.inverseLift rfl hk w.inverseLift.hasOppositeRepresentatives hH hm z

variable [MeasurableSpace F] [MeasurableSpace w.domain]

/-- An inner pinned realization for a single grade-one term. -/
theorem exists_pinned (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (hr : 0 < r)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (μ : AdditiveHaarMeasure F) (b : WallBlock)
    (tests : w.ReflectedTests σ (p.quotientMeasure μ w) ⟨[(1, b)]⟩ (p.wallVector r))
    (x : P.ComplexDual) : ∃ N : w.MeromorphicFamily σ x,
      N.ByIntegral (p.quotientMeasure μ w) (p.pinnedMultiplier b.grade r) := by
  have hk : w.rep ∈ R.maximalCompact := hw ▸ p.compact_weyl
  obtain ⟨N, hN⟩ := tests.exists_pinned hk hu hi (p.wallVector_ne hr) (p.heightAlong hw hr)
    (p.reverse_heightAlong hP hw hr) x
  have e : p.pinnedMultiplier b.grade r = fun t : P.ComplexDual =>
      WallSpectrum.pinned ⟨[(1, b)]⟩ (t (p.wallVector r)) :=
    funext fun t => (WallSpectrum.pinned_single b (t (p.wallVector r))).symm
  rw [e]
  exact ⟨N, hN⟩

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
