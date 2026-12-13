import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerArchimedeanLift
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.KazhdanPatterson.KPFiniteFlatTranslation
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Compact finiteness of factored rank-two sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.Archimedean
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical Pointwise

attribute [local instance] trivialCoefficientAction

universe u

private theorem mul_mul_mul_comm_of_commute {H : Type*} [Group H] {b c : H} (h : Commute b c)
    {a d : H} : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, ← mul_assoc b, h.eq, mul_assoc, mul_assoc]

section Products

variable {X Y T ι : Type*}

private theorem finite_span_precomp (f : T → X → ℂ)
    (hf : Module.Finite ℂ (Submodule.span ℂ (Set.range f))) (b : Y → X)
    {U : Type*} (a : U → T) :
    Module.Finite ℂ (Submodule.span ℂ (Set.range fun t y => f (a t) (b y))) := by
  let L : (X → ℂ) →ₗ[ℂ] (Y → ℂ) := LinearMap.funLeft ℂ ℂ b
  have : Module.Finite ℂ ((Submodule.span ℂ (Set.range f)).map L) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hf).map L)
  apply Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range f)).map L)
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨a t, rfl⟩, rfl⟩

private theorem finite_span_mul (f g : T → X → ℂ)
    (hf : Module.Finite ℂ (Submodule.span ℂ (Set.range f)))
    (hg : Module.Finite ℂ (Submodule.span ℂ (Set.range g))) :
    Module.Finite ℂ (Submodule.span ℂ (Set.range fun t x => f t x * g t x)) := by
  let M := Submodule.span ℂ (Set.range f) * Submodule.span ℂ (Set.range g)
  have : Module.Finite ℂ M := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp hf).mul (Module.Finite.iff_fg.mp hg))
  apply Submodule.finiteDimensional_of_le (S₂ := M)
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨t, rfl⟩) (Submodule.subset_span ⟨t, rfl⟩)

private theorem finite_span_prod (s : Finset ι) (f : ι → T → X → ℂ)
    (hf : ∀ i, Module.Finite ℂ (Submodule.span ℂ (Set.range (f i)))) :
    Module.Finite ℂ (Submodule.span ℂ (Set.range fun t x => ∏ i ∈ s, f i t x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_singleton _ |>.subset
      (by rintro _ ⟨t, rfl⟩; rfl)))
  | @insert i s hi ih =>
    have he (t : T) (x : X) : (∏ j ∈ insert i s, f j t x) = f i t x * ∏ j ∈ s, f j t x :=
      Finset.prod_insert hi
    rw [show (fun t x => ∏ j ∈ insert i s, f j t x) = _ from funext fun t => funext (he t)]
    exact finite_span_mul (f i) (fun t x => ∏ j ∈ s, f j t x) (hf i) ih

end Products

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "Place" => NumberField.InfinitePlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "U₂" => unitaryCompact ℂ 2

include hj in
theorem kpRankTwo_projection_complexLift (x : InfiniteAdelicGL K 2) :
    p (kpAdelicComplexLift D j (fun w => kpRankTwoComplexEval w x)) = AdelicGL.ofInfinite K 2 x := by
  rw [← coverMap_kpComplexLiftFamily_apply]
  exact kpRankTwoComplexLiftFamily_projection D hj x

include hj in
theorem kpRankTwo_exists_finite_mul_complexLift (e : E) :
    ∃ (g : kpFiniteAdelicCover D) (x : Place → G), e = g.val * kpAdelicComplexLift D j x := by
  let x := fun w => kpRankTwoComplexEval w (AdelicGL.infinite K 2 (p e))
  have hg : e * (kpAdelicComplexLift D j x)⁻¹ ∈ kpFiniteAdelicCover D := by
    change AdelicGL.infinite K 2 (p _) = 1
    rw [map_mul, map_inv, kpRankTwo_projection_complexLift D hj, map_mul, map_inv,
      AdelicGL.infinite_ofInfinite, mul_inv_cancel]
  exact ⟨⟨_, hg⟩, x, (inv_mul_cancel_right _ _).symm⟩

include hj in
theorem kpRankTwo_exists_coefficient_mul_unitaryLift (k : infiniteCompactPreimage p) :
    ∃ (a : rootsOfUnity n K) (y : Place → U₂),
      k.val = inl _ a * kpAdelicComplexLift D j (fun w => (y w).val) := by
  obtain ⟨x, hx, he⟩ := k.property
  let y (w : Place) : U₂ := ⟨kpRankTwoComplexEval w x,
    ((mem_standardInfiniteCompact_iff K 2 x).mp hx).2 ⟨w, IsTotallyComplex.isComplex w⟩⟩
  let t := kpAdelicComplexLift D j (fun w => (y w).val)
  have ht : p t = p k.val := (kpRankTwo_projection_complexLift D hj x).trans he
  have ha := (kpNumberFieldAdelicProjection_eq_one_iff D (k.val * t⁻¹)).mp
    (by rw [map_mul, map_inv, ht, mul_inv_cancel])
  exact ⟨_, y, (mul_inv_eq_iff_eq_mul.mp ha)⟩

set_option maxHeartbeats 500000 in
include hj in
/-- A factored section is compact-finite at infinity if each of its complex factors is. -/
theorem IsKPComplexSectionFactorization.rankTwo_isInfiniteCompactFinite
    {f : E → ℂ} {B : kpFiniteAdelicCover D → ℂ} {F : Place → G → ℂ}
    (hf : IsKPComplexSectionFactorization D j f B F)
    (hF : ∀ w, F w ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) U₂) :
    IsInfiniteCompactFinite p f := by
  choose g x hdecomp using kpRankTwo_exists_finite_mul_complexLift D hj
  choose a y hk using kpRankTwo_exists_coefficient_mul_unitaryLift D hj
  let z (c : rootsOfUnity n K) : kpFiniteAdelicCover D := ⟨inl _ c, inl_mem_kpFiniteAdelicCover D c⟩
  let C (c : rootsOfUnity n K) (e : E) := B (g e * z c)
  let T (w : Place) (k : infiniteCompactPreimage p) (e : E) := F w (x e w * (y k w).val)
  have he (k : infiniteCompactPreimage p) (e : E) :
      f (e * k.val) = C (a k) e * ∏ w, T w k e := by
    have hc := kpAdelicComplexLift_commute_kpFiniteAdelicCover D j (x e) (z (a k))
    have he' : e * k.val = (g e * z (a k)).val *
        kpAdelicComplexLift D j (x e * fun w => (y k w).val) := by
      refine (congrArg₂ (· * ·) (hdecomp e) (hk k)).trans ?_
      rw [map_mul, Subgroup.coe_mul]
      exact mul_mul_mul_comm_of_commute hc
    rw [he']
    exact hf (g e * z (a k)) (x e * fun w => (y k w).val)
  have hC : Module.Finite ℂ (Submodule.span ℂ (Set.range C)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range C))
  have hT (w : Place) : Module.Finite ℂ (Submodule.span ℂ (Set.range (T w))) :=
    finite_span_precomp (fun k : U₂ => fun b : G => F w (b * k.val))
      (hF w) (fun e => x e w) (fun k => y k w)
  change Module.Finite ℂ (Submodule.span ℂ (Set.range fun k : infiniteCompactPreimage p =>
    fun e => f (e * k.val)))
  rw [show (fun k : infiniteCompactPreimage p => fun e => f (e * k.val)) = _ from
    funext fun k => funext (he k)]
  exact finite_span_mul (fun k => C (a k)) (fun k e => ∏ w, T w k e)
    (finite_span_precomp C hC id a) (finite_span_prod Finset.univ T hT)

include hj in
/-- The archimedean compact preimage commutes with the finite cover. -/
theorem kpRankTwo_infiniteCompact_commute_finite
    (k : infiniteCompactPreimage p) (h : kpFiniteAdelicCover D) : Commute k.val h.val := by
  obtain ⟨a, y, he⟩ := kpRankTwo_exists_coefficient_mul_unitaryLift D hj k
  rw [he]
  exact Commute.mul_left (kpNumberFieldAdelicProjection_ker_commute D _
    (kpNumberFieldAdelicProjection_inl D a) _) (kpAdelicComplexLift_commute_kpFiniteAdelicCover D j _ h)

include hj in
/-- Finite adelic right translation preserves compact finiteness at infinity. -/
theorem kpRankTwo_isInfiniteCompactFinite_mul_right {f : E → ℂ}
    (hf : IsInfiniteCompactFinite p f) (h : kpFiniteAdelicCover D) :
    IsInfiniteCompactFinite p (fun e => f (e * h.val)) := by
  let T (k : infiniteCompactPreimage p) (e : E) := f (e * k.val)
  have he (k : infiniteCompactPreimage p) (e : E) : f (e * k.val * h.val) = T k (e * h.val) := by
    rw [mul_assoc, (kpRankTwo_infiniteCompact_commute_finite D hj k h).eq, ← mul_assoc]
  change Module.Finite ℂ (Submodule.span ℂ (Set.range fun k : infiniteCompactPreimage p =>
    fun e => f (e * k.val * h.val)))
  rw [show (fun k : infiniteCompactPreimage p => fun e => f (e * k.val * h.val)) = _ from
    funext fun k => funext (he k)]
  exact finite_span_precomp T hf (fun e => e * h.val) id

end Langlands.KazhdanPatterson
