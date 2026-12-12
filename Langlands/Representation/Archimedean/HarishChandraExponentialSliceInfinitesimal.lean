import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEquivariance

noncomputable section

open Filter Function NormedSpace Set
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- The infinitesimal adjoint action in split product coordinates. -/
def exponentialSliceInfinitesimalCoordinates (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a)) :
    Params(a) →L[ℝ] Params(a) :=
  let M := fixedExponentialSliceBlockEquiv I a ha
  M.symm.toContinuousLinearMap.comp ((continuousLieAdjoint (G := G) I X.val).comp M.toContinuousLinearMap)

/-- The transverse block of the infinitesimal action of the fixed Lie algebra. -/
def exponentialSliceOrbitAdjointField (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a)) :
    Orbit(a) →L[ℝ] Orbit(a) :=
  (ContinuousLinearMap.fst ℝ Orbit(a) Fixed(a)).comp
    ((exponentialSliceInfinitesimalCoordinates I a ha X).comp
      (ContinuousLinearMap.inl ℝ Orbit(a) Fixed(a)))

/-- The fixed block of the infinitesimal action of the fixed Lie algebra. -/
def exponentialSliceFixedAdjointField (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a)) :
    Fixed(a) →L[ℝ] Fixed(a) :=
  (ContinuousLinearMap.snd ℝ Orbit(a) Fixed(a)).comp
    ((exponentialSliceInfinitesimalCoordinates I a ha X).comp
      (ContinuousLinearMap.inr ℝ Orbit(a) Fixed(a)))

/-- The exponential of each fixed parameter commutes with the base point. -/
theorem commute_boundarylessExponential_fixed (a : G) (X : Fixed(a)) (t : ℝ) :
    Commute (boundarylessExponential (G := G) I (t • X.val)) a := by
  let A : E →L[ℝ] E := groupTangentConjugation I a
  have hX : A X.val = X.val := by
    have h := X.property
    change A X.val - X.val = 0 at h
    exact sub_eq_zero.mp h
  have h := conjugation_boundarylessExponential I a (t • X.val)
  change a * boundarylessExponential I (t • X.val) * a⁻¹ = boundarylessExponential I (A (t • X.val)) at h
  rw [map_smul, hX] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

omit [I.Boundaryless] [T2Space G] in
private theorem exponentialSliceAdjointCoordinates_one (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (p : Params(a)) :
    exponentialSliceAdjointCoordinates I a ha (1 : G) p = p := by
  let M := fixedExponentialSliceBlockEquiv I a ha
  let A : E →L[ℝ] E := groupTangentConjugation I (1 : G)
  change M.symm (A (M p)) = p
  have hA : A = ContinuousLinearMap.id ℝ E := groupTangentConjugation_one I
  rw [hA, ContinuousLinearMap.id_apply, M.symm_apply_apply]

/-- Differentiating the linear adjoint coordinates at time zero gives
    the conjugated infinitesimal adjoint action. -/
theorem hasDerivAt_exponentialSliceAdjointCoordinates (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a)) (p : Params(a)) :
    HasDerivAt (fun t : ℝ => exponentialSliceAdjointCoordinates I a ha
      (boundarylessExponential (G := G) I (t • X.val)) p)
      (exponentialSliceInfinitesimalCoordinates I a ha X p) 0 := by
  let M := fixedExponentialSliceBlockEquiv I a ha
  let S : E →L[ℝ] E := continuousLieAdjoint (G := G) I X.val
  let Z : 𝔤 := X.val
  have heq (t : ℝ) :
      (groupTangentConjugation I (boundarylessExponential (G := G) I (t • X.val)) : E →L[ℝ] E) =
        exp (t • S) :=
    (congrArg (fun k : G => (groupTangentConjugation I k : E →L[ℝ] E))
      (boundarylessExponential_smul_eq_time I X.val t)).trans
      (groupTangentConjugation_boundarylessOneParameterSubgroup I Z t)
  have hS := hasDerivAt_exp_smul_const S (0 : ℝ)
  rw [zero_smul, exp_zero, one_mul] at hS
  let ev := M.symm.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (M p))
  have h := ev.hasFDerivAt.comp_hasDerivAt 0 hS
  have hfun : (fun t : ℝ => exponentialSliceAdjointCoordinates I a ha
      (boundarylessExponential (G := G) I (t • X.val)) p) = (ev ∘ fun t => exp (t • S)) :=
    funext fun t => congrArg ev (heq t)
  exact hfun.symm ▸ h

/-- The infinitesimal adjoint coordinate map is block diagonal. -/
theorem exponentialSliceInfinitesimalCoordinates_eq_blocks (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X : Fixed(a))
    (p : Params(a)) :
    exponentialSliceInfinitesimalCoordinates I a ha X p =
      (exponentialSliceOrbitAdjointField I a ha X p.1, exponentialSliceFixedAdjointField I a ha X p.2) := by
  let N := exponentialSliceInfinitesimalCoordinates I a ha X
  let g (t : ℝ) := boundarylessExponential (G := G) I (t • X.val)
  let p₁ : Params(a) := (p.1, 0)
  let p₂ : Params(a) := (0, p.2)
  have hd₁ := (ContinuousLinearMap.snd ℝ Orbit(a) Fixed(a)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exponentialSliceAdjointCoordinates I a ha X p₁)
  have hd₂ := (ContinuousLinearMap.fst ℝ Orbit(a) Fixed(a)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exponentialSliceAdjointCoordinates I a ha X p₂)
  have h₁ : (fun t : ℝ => (exponentialSliceAdjointCoordinates I a ha (g t) p₁).2) = fun _ => 0 := by
    funext t
    apply Subtype.ext
    exact (exponentialSliceAdjointCoordinates_components I a ha
      (commute_boundarylessExponential_fixed I a X t) p₁).2.trans (map_zero _)
  have h₂ : (fun t : ℝ => (exponentialSliceAdjointCoordinates I a ha (g t) p₂).1) = fun _ => 0 := by
    funext t
    apply Subtype.ext
    exact (exponentialSliceAdjointCoordinates_components I a ha
      (commute_boundarylessExponential_fixed I a X t) p₂).1.trans (map_zero _)
  have hd₁' : HasDerivAt (fun t : ℝ => (exponentialSliceAdjointCoordinates I a ha (g t) p₁).2)
      (N p₁).2 0 := hd₁
  have hd₂' : HasDerivAt (fun t : ℝ => (exponentialSliceAdjointCoordinates I a ha (g t) p₂).1)
      (N p₂).1 0 := hd₂
  rw [h₁] at hd₁'
  rw [h₂] at hd₂'
  have hz₁ := hd₁'.unique (hasDerivAt_const (0 : ℝ) (0 : Fixed(a)))
  have hz₂ := hd₂'.unique (hasDerivAt_const (0 : ℝ) (0 : Orbit(a)))
  have hp : p = p₁ + p₂ := by simp [p₁, p₂, Prod.mk_add_mk]
  change N p = ((N p₁).1, (N p₂).2)
  rw [hp, map_add]
  exact Prod.ext (by rw [Prod.fst_add, hz₂, add_zero]) (by rw [Prod.snd_add, hz₁, zero_add])

omit [T2Space G] in
/-- The fixed block acts by the bracket in the fixed Lie algebra. -/
theorem exponentialSliceFixedAdjointField_apply (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (X Y : Fixed(a)) :
    let X₀ : realAdjointFixedSubalgebra I a := X
    let Y₀ : realAdjointFixedSubalgebra I a := Y
    exponentialSliceFixedAdjointField I a ha X Y = ⁅X₀, Y₀⁆ := by
  intro X₀ Y₀
  let M := fixedExponentialSliceBlockEquiv I a ha
  let Z₀ : realAdjointFixedSubalgebra I a := ⁅X₀, Y₀⁆
  let Z : Fixed(a) := Z₀
  have hZ : M (0, Z) = continuousLieAdjoint (G := G) I X.val Y.val := by
    change (0 : E) + Z.val = _
    rw [zero_add]
    exact (continuousLieAdjoint_apply I X₀.val Y₀.val).symm
  change (M.symm (continuousLieAdjoint (G := G) I X.val (M (0, Y)))).2 = Z
  rw [show M (0, Y) = Y.val by simp [M], ← hZ, M.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- In the exponential chart the infinitesimal conjugation field of a fixed
    generator is its block linear adjoint field. -/
theorem coordinateConjugationField_exponentialSlice (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (e : OpenPartialHomeomorph Params(a) G)
    (hs : ContMDiffOn I 𝓘(ℝ, Params(a)) ∞ e.symm e.target)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    (X : Fixed(a)) {p : Params(a)} (hp : p ∈ e.source) :
    coordinateConjugationField I e X.val p = exponentialSliceInfinitesimalCoordinates I a ha X p := by
  let s : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight X.val
  let g := boundarylessExponential (G := G) I ∘ s
  let C (k : G) := k * e p * k⁻¹
  let q (t : ℝ) := exponentialSliceAdjointCoordinates I a ha (g t) p
  have hg₀ : g 0 = 1 := by
    change boundarylessExponential I (s 0) = (1 : G)
    rw [map_zero, boundarylessExponential_zero]
  have hg : HasMFDerivAt 𝓘(ℝ, ℝ) I g 0 s := by
    have h : HasMFDerivAt 𝓘(ℝ, E) I (boundarylessExponential (G := G) I) (s 0)
        (ContinuousLinearMap.id ℝ E) := by
      rw [map_zero]
      exact hasMFDerivAt_boundarylessExponential_zero I
    exact (h.comp 0 s.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  have hq : HasDerivAt q (exponentialSliceInfinitesimalCoordinates I a ha X p) 0 :=
    hasDerivAt_exponentialSliceAdjointCoordinates I a ha X p
  have hq₀ : q 0 = p := by
    change exponentialSliceAdjointCoordinates I a ha (g 0) p = p
    rw [hg₀, exponentialSliceAdjointCoordinates_one]
  have hqs : ∀ᶠ t : ℝ in 𝓝 0, q t ∈ e.source := by
    have hu := hq.continuousAt
    rw [ContinuousAt, hq₀] at hu
    exact hu.eventually (e.open_source.mem_nhds hp)
  have hC₀ : C (g 0) = e p := by simp [C, hg₀]
  have hCo : ContMDiff I I ∞ C := (contMDiff_id.mul contMDiff_const).mul contMDiff_id.inv
  have hC : HasMFDerivAt I I C (g 0) (mfderiv I I C 1) := by
    rw [hg₀]
    exact (hCo.mdifferentiable (by simp) 1).hasMFDerivAt
  have he : HasMFDerivAt I 𝓘(ℝ, Params(a)) e.symm (C (g 0))
      (mfderiv I 𝓘(ℝ, Params(a)) e.symm (e p)) := by
    rw [hC₀]
    exact ((hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  let M : ℝ →L[ℝ] Params(a) :=
    (mfderiv I 𝓘(ℝ, Params(a)) e.symm (e p)).comp ((mfderiv I I C 1).comp s)
  have hd : HasFDerivAt (e.symm ∘ C ∘ g) M 0 := (he.comp 0 (hC.comp 0 hg)).hasFDerivAt
  have heq : q =ᶠ[𝓝 0] e.symm ∘ C ∘ g := by
    filter_upwards [hqs] with t ht
    have h := fixedExponentialConjugationSlice_adjointCoordinates I a ha
      (commute_boundarylessExponential_fixed I a X t) p
    change fixedExponentialConjugationSlice I a (q t) =
      g t * fixedExponentialConjugationSlice I a p * (g t)⁻¹ at h
    rw [hφ ht, hφ hp] at h
    change q t = e.symm (g t * e p * (g t)⁻¹)
    rw [← h, e.left_inv ht]
  have h := (hd.hasDerivAt.congr_of_eventuallyEq heq).unique hq
  change mfderiv I 𝓘(ℝ, Params(a)) e.symm (e p) (mfderiv I I C 1 (s 1)) = _ at h
  rwa [show s 1 = X.val from one_smul ℝ X.val] at h

/-- The derivative of the slice density in a fixed adjoint direction vanishes. -/
theorem fderiv_fixedExponentialSliceDensity_zero_fst_apply_adjoint
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (L : Params(a) ≃L[ℝ] E) (X Y : Fixed(a))
    (hd : DifferentiableAt ℝ (fun y : Fixed(a) => fixedExponentialSliceDensity I a L (0, y)) Y) :
    fderiv ℝ (fun y : Fixed(a) => fixedExponentialSliceDensity I a L (0, y)) Y
      (exponentialSliceFixedAdjointField I a ha X Y) = 0 := by
  let σ (y : Fixed(a)) := fixedExponentialSliceDensity I a L (0, y)
  let p : Params(a) := (0, Y)
  let g (t : ℝ) := boundarylessExponential (G := G) I (t • X.val)
  let q (t : ℝ) := exponentialSliceAdjointCoordinates I a ha (g t) p
  have hg (t : ℝ) : Commute (g t) a := commute_boundarylessExponential_fixed I a X t
  have hfst (t : ℝ) : (q t).1 = 0 := by
    apply Subtype.ext
    exact (exponentialSliceAdjointCoordinates_components I a ha (hg t) p).1.trans (map_zero _)
  have hg₀ : g 0 = 1 := by simp [g, boundarylessExponential_zero]
  have hq₀ : q 0 = p := by
    change exponentialSliceAdjointCoordinates I a ha (g 0) p = p
    rw [hg₀, exponentialSliceAdjointCoordinates_one]
  have hq : HasDerivAt q (exponentialSliceInfinitesimalCoordinates I a ha X p) 0 :=
    hasDerivAt_exponentialSliceAdjointCoordinates I a ha X p
  have hsnd := (ContinuousLinearMap.snd ℝ Orbit(a) Fixed(a)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hq₂ : HasDerivAt (fun t => (q t).2) (exponentialSliceFixedAdjointField I a ha X Y) 0 := by
    change HasDerivAt (fun t => (q t).2)
      (exponentialSliceInfinitesimalCoordinates I a ha X p).2 0 at hsnd
    rw [exponentialSliceInfinitesimalCoordinates_eq_blocks] at hsnd
    exact hsnd
  have hY : (q 0).2 = Y := congrArg Prod.snd hq₀
  have hd' : HasFDerivAt σ (fderiv ℝ σ Y) ((q 0).2) := hY.symm ▸ hd.hasFDerivAt
  have hc := hd'.comp_hasDerivAt 0 hq₂
  have hconst : (σ ∘ fun t => (q t).2) = fun _ => σ Y := by
    funext t
    have h := fixedExponentialSliceDensity_adjointCoordinates I hclass a ha L (hg t) p
    have hq' : q t = (0, (q t).2) := Prod.ext (hfst t) rfl
    change fixedExponentialSliceDensity I a L (q t) = σ Y at h
    rw [hq'] at h
    exact h
  rw [hconst] at hc
  exact hc.unique (hasDerivAt_const (0 : ℝ) (σ Y))

end Langlands.Archimedean
