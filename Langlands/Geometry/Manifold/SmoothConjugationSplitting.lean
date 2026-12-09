import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Smooth variation of a split conjugation difference -/

noncomputable section

open Function Langlands.LinearAlgebra Set TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- The derivative at the identity of conjugation is smooth in the conjugator. -/
theorem contMDiff_groupTangentConjugation :
    ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun g : G ↦ (show E →L[ℝ] E from groupTangentConjugation I g)) := by
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  intro a
  let C (x h : G) : G := x * h * x⁻¹
  have hf : ContMDiffAt (I.prod I) I ∞ (Function.uncurry C) (a, 1) :=
    ((contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv).contMDiffAt
  have h := ContMDiffAt.mfderiv (m := ∞) C (fun _ : G ↦ (1 : G))
    hf contMDiffAt_const (by simp)
  let e := trivializationAt E (TangentSpace I (M := G)) (1 : G)
  have he : (1 : G) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (1 : G)
  let A : E →L[ℝ] E := e.continuousLinearMapAt ℝ (1 : G)
  let B : E →L[ℝ] E := e.symmL ℝ (1 : G)
  have hcoords (c : G → G) (hc : c = fun _ ↦ 1)
      (D : ∀ x : G, TangentSpace I (1 : G) →L[ℝ] TangentSpace I (c x)) :
      inTangentCoordinates I I (fun _ ↦ (1 : G)) c D a =
        fun x ↦ A.comp ((D x : E →L[ℝ] E).comp B) := by
    subst c
    rfl
  rw [hcoords (fun x ↦ C x 1) (by funext x; simp [C])] at h
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
    (fun x ↦ A.comp ((groupTangentConjugation I x).comp B)) a at h
  have hBA (v : E) : B (A v) = v := e.symmL_continuousLinearMapAt he v
  let restore (D : E →L[ℝ] E) := B.comp (D.comp A)
  have hrestore : ContDiff ℝ ∞ restore :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have heq : (fun x : G ↦ (show E →L[ℝ] E from groupTangentConjugation I x)) =
      restore ∘ (fun x : G ↦ A.comp ((groupTangentConjugation I x).comp B)) := by
    funext x
    refine ContinuousLinearMap.ext fun v ↦ ?_
    let D : E →L[ℝ] E := groupTangentConjugation I x
    change D v = B (A (D (B (A v))))
    rw [hBA, hBA]
  rw [heq]
  exact hrestore.contMDiff.contMDiffAt.comp a h

local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))
local notation "Slice(" a ")" => LinearMap.ker (D(a))
local notation "P(" a ")" => Orbit(a) × Slice(a)

/-- Use the conjugation difference at `g` on the orbit space at `a`, together
with inclusion of the fixed space at `a`. -/
def conjugationTransverseMap (a g : G) : P(a) →L[ℝ] E :=
  let orb := (Orbit(a)).subtypeL.comp (ContinuousLinearMap.fst ℝ (Orbit(a)) (Slice(a)))
  let fix := (Slice(a)).subtypeL.comp (ContinuousLinearMap.snd ℝ (Orbit(a)) (Slice(a)))
  let A : E →L[ℝ] E := groupTangentConjugation I g⁻¹
  (A - ContinuousLinearMap.id ℝ E).comp orb + fix

omit [LieGroup I ∞ G] in
theorem conjugationTransverseMap_apply (a g : G) (p : P(a)) :
    conjugationTransverseMap I a g p = D(g) p.1 + (p.2 : E) := rfl

/-- The map from the fixed pair of parameter spaces varies smoothly. -/
theorem contMDiff_conjugationTransverseMap (a : G) :
    ContMDiff I 𝓘(ℝ, P(a) →L[ℝ] E) ∞ (conjugationTransverseMap I a) := by
  let A := (Orbit(a)).subtypeL.comp (ContinuousLinearMap.fst ℝ (Orbit(a)) (Slice(a)))
  let B := (Slice(a)).subtypeL.comp (ContinuousLinearMap.snd ℝ (Orbit(a)) (Slice(a)))
  let F (x : E →L[ℝ] E) : P(a) →L[ℝ] E := x.comp A + B
  have hF : ContDiff ℝ ∞ F := (contDiff_id.clm_comp contDiff_const).add contDiff_const
  have hD : ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun g : G ↦ (show E →L[ℝ] E from groupTangentConjugation I g⁻¹) -
        ContinuousLinearMap.id ℝ E) :=
    ((contMDiff_groupTangentConjugation I).comp (contMDiff_inv I ∞)).sub contMDiff_const
  exact hF.contMDiff.comp hD

/-- The decomposition into a conjugation direction and a fixed-slice
direction has a smooth inverse near a point with complementary spaces. -/
theorem exists_smooth_conjugationTransverseInverse [FiniteDimensional ℝ E] (a : G)
    (hs : IsCompl (LinearMap.range (D(a))) (LinearMap.ker (D(a)))) :
    ∃ V : Opens G, a ∈ V ∧
      ContMDiffOn I 𝓘(ℝ, E →L[ℝ] P(a)) ∞
        (fun g ↦ (conjugationTransverseMap I a g).inverse) V ∧
      ∀ g ∈ V, (conjugationTransverseMap I a g).IsInvertible := by
  let : CompleteSpace P(a) := FiniteDimensional.complete ℝ P(a)
  let e := (rangeKerSliceEquiv (D(a)) hs).toContinuousLinearEquiv
  have he : conjugationTransverseMap I a a = (e : P(a) →L[ℝ] E) :=
    ContinuousLinearMap.ext fun p ↦ rfl
  let V : Opens G :=
    ⟨{g | (conjugationTransverseMap I a g).IsInvertible},
      ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
        (contMDiff_conjugationTransverseMap I a).continuous⟩
  have hV : a ∈ V := ⟨e, he.symm⟩
  refine ⟨V, hV, ?_, fun _ hg ↦ hg⟩
  intro g hg
  have hg' : (conjugationTransverseMap I a g).IsInvertible := hg
  exact (hg'.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp_contMDiffWithinAt g
    ((contMDiff_conjugationTransverseMap I a).contMDiffAt.contMDiffWithinAt)

end Langlands.Geometry.Manifold
