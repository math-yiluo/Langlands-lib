import Langlands.Representation.Aubert.General.NestedParabolicTransitivity
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Inducing an intertwining operator from a common larger Levi -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open scoped Pointwise
open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v i

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G}

/-- Common outer parabolic with its actual projection to the Levi. -/
structure OuterParabolic (Q L U : Subgroup G) where
  split : IsSemidirectDecomposition Q L U
  closedLevi : IsClosed (L : Set G)
  closedRadical : IsClosed (U : Set G)
  continuous : Continuous split.projection
  unimodular : IsUnimodularModulus U closedRadical

/-- Parabolic inside `Q` with the literal intersection as parabolic in `L`. -/
structure Refinement (D : OuterParabolic Q L U) where
  P : Subgroup G
  M : Subgroup G
  N : Subgroup G
  split : IsSemidirectDecomposition P M N
  closed : IsClosed (N : Set G)
  unimodular : IsUnimodularModulus N closed
  parabolic_le : P ≤ Q
  levi_le : M ≤ L
  innerSplit : IsSemidirectDecomposition (P.subgroupOf L) (M.subgroupOf L) (N.subgroupOf L)
  radical : (N : Set G) = (L ⊓ N : Subgroup G) * (U : Set G)

/-- Positive half modulus in the outer Levi. -/
def OuterParabolic.half (D : OuterParabolic Q L U) : L →* ℂˣ :=
  HaarModulus.closedHalfCharacter U D.closedRadical L D.split.levi_le_normalizer

namespace Refinement

variable {D : OuterParabolic Q L U} (S : Refinement D)

/-- Direct normalized induction to `G`. -/
abbrev direct (A : SmoothRep.{0,u,v} ℂ S.M) :=
  (normalizedInductionFunctor S.split S.closed).obj A

/-- Normalized induction inside the outer Levi. -/
abbrev inside (A : SmoothRep.{0,u,v} ℂ S.M) :=
  (leviNormalizedInductionFunctor D.closedLevi S.levi_le S.innerSplit S.closed).obj A

variable [SecondCountableTopology G]

/-- Expand a section into the normalized iterated model, deriving the half-character
identity from the two radicals. -/
def expand (A : SmoothRep.{0,u,v} ℂ S.M) :
    (S.direct A).representation.Equiv
      ((normalizedInductionFunctor D.split D.closedRadical).obj (S.inside A)).representation :=
  NestedInduction.equiv S.split D.split D.closedLevi S.levi_le S.innerSplit S.closed
    D.closedRadical S.parabolic_le (NestedParabolic.unipotent_le S.radical) D.continuous
    S.unimodular D.unimodular (NestedParabolic.halfCharacterProduct S.split D.split
      D.closedLevi S.closed D.closedRadical S.parabolic_le S.radical D.continuous S.innerSplit) A

/-- The inner section at `x`, with the outer half modulus removed. -/
def slice (A : SmoothRep.{0,u,v} ℂ S.M) (x : G) : S.direct A →ₗ[ℂ] S.inside A where
  toFun f := (S.expand A f).1.1 x
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

theorem slice_eval (A : SmoothRep.{0,u,v} ℂ S.M) (f : S.direct A) (x : G) (l : L) :
    (S.slice A x f).1.1 l = ((D.half l)⁻¹ : ℂˣ) • f.1.1 ((l : G) * x) := rfl

@[simp] theorem slice_one (A : SmoothRep.{0,u,v} ℂ S.M) (f : S.direct A) (x : G) :
    (S.slice A x f).1.1 1 = f.1.1 x := by
  rw [slice_eval, map_one, inv_one, one_smul, Subgroup.coe_one, one_mul]

variable {S T : Refinement D} {A : SmoothRep.{0,u,v} ℂ S.M} {B : SmoothRep.{0,u,v} ℂ T.M}

/-- Apply the inner intertwiner pointwise in the outer model, then flatten. -/
def induce (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation) :
    (S.direct A).representation.IntertwiningMap (T.direct B).representation :=
  (T.expand B).symm.toIntertwiningMap.comp
    ((SmoothRep.hom ((normalizedInductionFunctor D.split D.closedRadical).map
      (SmoothRep.ofHom J))).comp (S.expand A).toIntertwiningMap)

theorem slice_induce (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (f : S.direct A) (x : G) :
    T.slice B x (induce J f) = J (S.slice A x f) := by
  let F := SmoothRep.hom ((normalizedInductionFunctor D.split D.closedRadical).map
    (SmoothRep.ofHom J))
  change (T.expand B ((T.expand B).symm (F (S.expand A f)))).1.1 x = _
  rw [Representation.Equiv.apply_symm_apply]
  rfl

theorem induce_eval (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (f : S.direct A) (x : G) :
    (induce J f).1.1 x = (J (S.slice A x f)).1.1 1 := by
  rw [← slice_induce, slice_one]

/-- Every inner section occurs. This also allows testing the inner operator on slices. -/
theorem slice_surjective (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M) :
    Function.Surjective (S.slice A 1) := by
  intro φ
  obtain ⟨f, hf⟩ := normalizedInduction_eval_surjective D.split D.closedRadical D.continuous
    (S.inside A) φ
  refine ⟨(S.expand A).symm f, ?_⟩
  change (S.expand A ((S.expand A).symm f)).1.1 1 = φ
  rw [Representation.Equiv.apply_symm_apply]
  exact hf

theorem induce_injective : Function.Injective (induce (A := A) (B := B)) := by
  intro J J' h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  obtain ⟨f, rfl⟩ := S.slice_surjective A φ
  change J (S.slice A 1 f) = J' (S.slice A 1 f)
  rw [← slice_induce, ← slice_induce, h]

theorem induce_comp {R : Refinement D} {C : SmoothRep.{0,u,v} ℂ R.M}
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (J' : (T.inside B).representation.IntertwiningMap (R.inside C).representation) :
    induce (J'.comp J) = (induce J').comp (induce J) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (induce (J'.comp J) f).1.1 x = (induce J' (induce J f)).1.1 x
  rw [induce_eval, induce_eval, slice_induce]
  rfl

theorem induce_smul (r : ℂ)
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation) :
    induce (r • J) = r • induce J := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (induce (r • J) f).1.1 x = r • (induce J f).1.1 x
  rw [induce_eval, induce_eval]
  rfl

variable {Y : Subgroup G} [MeasurableSpace Y]

/-- A scalar Jacquet integral for the outer induction, with the inner functional applied
before integration. Both absolute convergence and the value are specified. -/
def IsOuterJacquet (w : G) (χ : Y →* ℂˣ) (μ : Measure Y)
    (Ω : S.inside A →ₗ[ℂ] ℂ) (Λ : S.direct A →ₗ[ℂ] ℂ) : Prop :=
  ∀ f, Integrable (fun y : Y => Ω (S.slice A (w⁻¹ * y) f) * (χ y : ℂ)⁻¹) μ ∧
    (∫ y, Ω (S.slice A (w⁻¹ * y) f) * (χ y : ℂ)⁻¹ ∂μ) = Λ f

/-- Transfer of the local-coefficient relation in a common outer convergence region.
The two inner functionals can already be continued. -/
theorem localCoefficient_induce {w : G} {χ : Y →* ℂˣ} {μ : Measure Y}
    {Ω : S.inside A →ₗ[ℂ] ℂ} {Λ : S.direct A →ₗ[ℂ] ℂ}
    {Ω' : T.inside B →ₗ[ℂ] ℂ} {Λ' : T.direct B →ₗ[ℂ] ℂ}
    (h : IsOuterJacquet w χ μ Ω Λ) (h' : IsOuterJacquet w χ μ Ω' Λ')
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (C : ℂ) (hC : ∀ φ, C * Ω' (J φ) = Ω φ) (f : S.direct A) :
    C * Λ' (induce J f) = Λ f := by
  rw [← (h' (induce J f)).2, ← (h f).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [slice_induce, ← mul_assoc, hC]

end Refinement
end Langlands.Endoscopy.GenericIntertwining
