import Langlands.Representation.Archimedean.CoverCompactDerivativeInversion

/-!
# Compact left word derivatives and translation operators

The left word derivatives are uniquely determined by the translation orbits.
Continuous linear operators commuting with left translation carry smooth
functions to smooth functions and commute with these derivatives.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Function Multiplicative Langlands.Analysis

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "γ" => R.compactOneParameter p
local notation "𝔨" => R.realKAlgebra

/-- The iterated left derivative of a continuous function, formed using
normed-space derivatives of translation orbits. -/
def coverCompactLeftWordDerivative : List 𝔨 → C(K, V) → C(K, V)
  | [], u => u
  | X :: w, u => deriv (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t))
      (coverCompactLeftWordDerivative w u)) 0

/-- A family with the left derivative property equals the canonical iterated
left derivatives of its zeroth member. -/
theorem eq_coverCompactLeftWordDerivative_of_family (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0)
    (w : List 𝔨) : D w = R.coverCompactLeftWordDerivative p w (D []) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    rw [coverCompactLeftWordDerivative, ← ih, (hD X w).deriv]

/-- Evaluation of a continuous-map derivative gives the pointwise derivative. -/
theorem hasDerivAt_apply_compactRightTranslate {X : 𝔨} {u du : C(K, V)}
    (h : HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) u) du 0) (k : K) :
    HasDerivAt (fun t : ℝ => u (k * γ X (ofAdd t))) (du k) 0 := by
  simpa only [comp_def, ContinuousMap.evalCLM_apply, compactRightTranslate_apply] using
    (ContinuousMap.evalCLM ℝ k).hasFDerivAt.comp_hasDerivAt 0 h

/-- A family of right derivatives in the supremum norm witnesses pointwise
smoothness along the compact one-parameter subgroups. -/
theorem isSmoothAlong_of_coverCompactRightDerivativeFamily (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0) :
    IsSmoothAlong γ (D []) :=
  ⟨fun w => D w, rfl, fun w => (D w).continuous, fun X w k =>
    R.hasDerivAt_apply_compactRightTranslate p (hD X w) k⟩

/-- Each member of a continuous right derivative family represents the
corresponding pointwise iterated right derivative. -/
theorem coe_eq_iteratedRightDerivative_of_family (D : List 𝔨 → C(K, V))
    (hD : ∀ X w, HasDerivAt (fun t : ℝ => compactRightTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0)
    (w : List 𝔨) : (D w : K → V) = iteratedRightDerivative γ w (D []) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    funext k
    simpa only [iteratedRightDerivative, rightDerivative, ← ih] using
      (R.hasDerivAt_apply_compactRightTranslate p (hD X w) k).deriv.symm

variable [CompleteSpace V]

include hp

/-- A right-smooth function has all of its iterated left derivatives in the
supremum norm. Each left word derivative is right-smooth. -/
theorem coverCompactLeftWordDerivative_properties (u : C(K, V)) (hu : IsSmoothAlong γ u)
    (w : List 𝔨) :
    IsSmoothAlong γ (R.coverCompactLeftWordDerivative p w u) ∧
      ∀ X, HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t))
        (R.coverCompactLeftWordDerivative p w u))
        (R.coverCompactLeftWordDerivative p (X :: w) u) 0 := by
  obtain ⟨D, hD₀, hD⟩ := R.exists_coverCompactRightTranslate_derivativeFamily p hp u hu
  let b := Module.finBasis ℝ 𝔨
  let M := R.coverCompactMixedDerivative p hp b D
  have he (v : List 𝔨) : M v [] = R.coverCompactLeftWordDerivative p v u := by
    have h := R.eq_coverCompactLeftWordDerivative_of_family p (fun v => M v [])
      (fun X v => R.hasDerivAt_coverCompactLeftTranslate_mixed p hp b D hD v X []) v
    rwa [show M [] [] = u from hD₀] at h
  rw [← he w]
  exact ⟨R.isSmoothAlong_of_coverCompactRightDerivativeFamily p (M w)
    (R.hasDerivAt_coverCompactRightTranslate_mixed p hp b D hD w), fun X => by
      rw [← he (X :: w)]
      exact R.hasDerivAt_coverCompactLeftTranslate_mixed p hp b D hD w X []⟩

/-- An operator commuting with left translations preserves right smoothness
and carries each left derivative to the derivative of the image. -/
theorem coverCompactLeftWordDerivative_map (T : C(K, V) →L[ℝ] C(K, V))
    (hT : ∀ k u, T (compactLeftTranslate k u) = compactLeftTranslate k (T u))
    (u : C(K, V)) (hu : IsSmoothAlong γ u) :
    IsSmoothAlong γ (T u) ∧ ∀ w,
      R.coverCompactLeftWordDerivative p w (T u) = T (R.coverCompactLeftWordDerivative p w u) := by
  let D (w : List 𝔨) := T (R.coverCompactLeftWordDerivative p w u)
  have hD (X : 𝔨) (w : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) (D w)) (D (X :: w)) 0 := by
    simpa only [D, comp_def, hT] using T.hasFDerivAt.comp_hasDerivAt 0
      ((R.coverCompactLeftWordDerivative_properties p hp u hu w).2 X)
  let b := Module.finBasis ℝ 𝔨
  let DR := R.coverCompactRightDerivativeOfLeft p hp b D
  have h₀ : DR [] = T u := R.coverCompactRightDerivativeOfLeft_nil p hp b D
  refine ⟨?_, fun w => (R.eq_coverCompactLeftWordDerivative_of_family p D hD w).symm⟩
  rw [← h₀]
  exact R.isSmoothAlong_of_coverCompactRightDerivativeFamily p DR
    (R.hasDerivAt_coverCompactRightDerivativeOfLeft p hp b D hD)

/-- Iterated left differentiation is additive on right-smooth functions. -/
theorem coverCompactLeftWordDerivative_add (u v : C(K, V))
    (hu : IsSmoothAlong γ u) (hv : IsSmoothAlong γ v) (w : List 𝔨) :
    R.coverCompactLeftWordDerivative p w (u + v) =
      R.coverCompactLeftWordDerivative p w u + R.coverCompactLeftWordDerivative p w v := by
  let D (l : List 𝔨) := R.coverCompactLeftWordDerivative p l u +
    R.coverCompactLeftWordDerivative p l v
  have hD (X : 𝔨) (l : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) (D l)) (D (X :: l)) 0 := by
    simpa only [D, ← compactLeftTranslateCLM_apply, map_add] using
      ((R.coverCompactLeftWordDerivative_properties p hp u hu l).2 X).fun_add
        ((R.coverCompactLeftWordDerivative_properties p hp v hv l).2 X)
  exact (R.eq_coverCompactLeftWordDerivative_of_family p D hD w).symm

/-- Iterated left differentiation is homogeneous on right-smooth functions. -/
theorem coverCompactLeftWordDerivative_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    [SMulCommClass ℝ 𝕜 V] (c : 𝕜) (u : C(K, V)) (hu : IsSmoothAlong γ u) (w : List 𝔨) :
    R.coverCompactLeftWordDerivative p w (c • u) = c • R.coverCompactLeftWordDerivative p w u := by
  let D (l : List 𝔨) := c • R.coverCompactLeftWordDerivative p l u
  have hD (X : 𝔨) (l : List 𝔨) :
      HasDerivAt (fun t : ℝ => compactLeftTranslate (γ X (ofAdd t)) (D l)) (D (X :: l)) 0 := by
    have h := ((R.coverCompactLeftWordDerivative_properties p hp u hu l).2 X).const_smul c
    apply h.congr_of_eventuallyEq
    filter_upwards with t
    ext k
    rfl
  exact (R.eq_coverCompactLeftWordDerivative_of_family p D hD w).symm

/-- For a fixed finite basis `b` and direction `X`, there is a constant `B ≥ 0`
such that the continuous right derivative `du` in direction `X` satisfies
`‖du‖ ≤ B * ∑ i, ‖R.coverCompactLeftWordDerivative p [b i] u‖` for every
right-smooth input `u`. The constant is independent of `u` and `du`. -/
theorem exists_norm_coverCompactRightDerivative_le_left {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔨) (X : 𝔨) :
    ∃ B ≥ (0 : ℝ), ∀ (u : C(K, V)) (_hu : IsSmoothAlong γ u) (du : C(K, V)),
      (du : K → V) = rightDerivative (γ X) u →
        ‖du‖ ≤ B * ∑ i, ‖R.coverCompactLeftWordDerivative p [b i] u‖ := by
  obtain ⟨B, hB, h⟩ := R.norm_coverCompactRightDerivativeOfLeft_singleton_le (V := V) p hp b X
  refine ⟨B, hB, fun u hu du hdu => ?_⟩
  let D (w : List 𝔨) := R.coverCompactLeftWordDerivative p w u
  let DR := R.coverCompactRightDerivativeOfLeft p hp b D
  have hDr := R.hasDerivAt_coverCompactRightDerivativeOfLeft p hp b D
    (fun Y w => (R.coverCompactLeftWordDerivative_properties p hp u hu w).2 Y)
  have h₀ : DR [] = u := R.coverCompactRightDerivativeOfLeft_nil p hp b D
  have he := R.coe_eq_iteratedRightDerivative_of_family p DR hDr [X]
  rw [h₀] at he
  have hdu' : DR [X] = du := ContinuousMap.ext fun k => congrFun (he.trans hdu.symm) k
  rw [← hdu']
  exact h D

end Langlands.RealReductive.RealReductiveGroup
