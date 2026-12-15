import Langlands.Representation.RealReductive.FullLeviRefinement
import Langlands.Representation.RealReductive.ParabolicInductionCongruence
import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum

/-! # Isometric comparison of the two realizations of cuspidal induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open ParabolicPair

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

theorem ParabolicPair.nilradical_eq_of_subgroup_eq {Q : ParabolicPair R}
    (h : P.nilradicalSubgroup = Q.nilradicalSubgroup) : P.nilradical = Q.nilradical := by
  have he : P.contractUnits = Q.contractUnits := by
    rw [P.contractUnits_eq_map_nilradicalSubgroup, Q.contractUnits_eq_map_nilradicalSubgroup, h]
  rw [← P.lieSubmodule_contractUnits, ← Q.lieSubmodule_contractUnits]
  congr 1

namespace CuspidalInductionStages

variable (d : CuspidalInductionStages P δ ν)

local notation "B" => d.refiningParabolic
local notation "Q" => d.leviParabolic
local notation "T" => sliceParabolic (B) (Q)
local notation "D" => refinement (B) (T)
local notation "σ" => refinementCoefficient (B) (T) (sliceCoefficient (B) (Q) d.onLevi)
local notation "ξ" => parabolicRefinementParameter (B) (T) (sliceExponent (B) (Q) d.leviExponent)
  d.refiningExponent
local notation "I" => normalizedInduction (Q) d.onLevi d.leviExponent
local notation "J" => normalizedInduction (B) (HilbertRepresentation.restrictToZeroLevi (B) (I))
  d.refiningExponent
local notation "F" => normalizedInduction d.fullParabolic d.onFull d.fullExponent

private theorem refined_split : (D).splitPart = d.fullParabolic.splitPart :=
  ((B).refinement_sliceParabolic_splitPart (Q)).trans (d.leviSplitPart.trans d.fullSplitPart.symm)

private theorem refined_nilradical : (D).nilradical = d.fullParabolic.nilradical := by
  apply nilradical_eq_of_subgroup_eq
  apply SetLike.coe_injective
  rw [(B).refinement_nilradicalSubgroup, (B).sliceParabolic_nilradicalSubgroup, d.fullNilradical]

private theorem refined_parameter : sameSplitParameter d.refined_split (ξ) = d.fullExponent := by
  apply DFunLike.ext
  intro H
  let X := LinearEquiv.ofEq _ _ d.refined_split.symm H
  have hx : (X : A) = H := rfl
  change (ξ) X = d.fullExponent H
  obtain ⟨⟨Y, Z⟩, h⟩ := ((B).refinementSplitEquiv (T)).surjective X
  let Y' : P.splitPart := ⟨Y, d.leviSplitPart.le Y.prop.1⟩
  let Z' : P.splitPart := ⟨Z, d.negRealExponent.1 Z.prop⟩
  have he : (H : A) = ((Y' + Z' : P.splitPart) : A) := by rw [← hx, ← h]; rfl
  have hm := (B).mem_zeroLevi_lieAlgebra.mp ((T).splitPart_le Y.prop)
  have hy : (Y : A) ∈ P.splitPartInZeroLevi (B) :=
    ⟨Y'.prop, ⟨⟨Y, hm.1⟩, hm.2, rfl⟩⟩
  rw [← h, parabolicRefinementParameter_apply, d.fullExponentRestriction H _ he, map_add,
    d.refiningExponentRestriction Z Z' rfl]
  exact congrArg (· + ν Z') (d.leviExponentOnZeroLevi ⟨Y, Y.prop.1⟩ Y' rfl hy)

private theorem refined_coefficient :
    ∃ e : (sameLeviCoefficient d.refined_split (σ)).Space ≃ₗᵢ[ℂ] d.onFull.Space,
      ∀ g x, e ((sameLeviCoefficient d.refined_split (σ)).action g x) = d.onFull.action g (e x) := by
  obtain ⟨a, ha⟩ := d.sameActionOnLevi
  obtain ⟨b, hb⟩ := d.sameActionOnFull
  refine ⟨a.symm.trans b, fun g x => ?_⟩
  let m : P.zeroLeviSubgroup := ⟨g, d.fullZeroLevi.le g.prop⟩
  let g' := Subgroup.inclusion (zeroLeviSubgroup_eq_of_splitPart_eq d.refined_split).symm.le g
  let n := ((B).fullLeviPairZeroEquiv (Q) (D)
    ((B).refinement_sliceParabolic_splitPart (Q))).symm g'
  change b (a.symm (d.onLevi.action n x)) = d.onFull.action g (b (a.symm x))
  rw [← hb m g rfl]
  apply congrArg b
  apply a.injective
  rw [a.apply_symm_apply, ha m n rfl]
  exact congrArg (d.onLevi.action n) (a.apply_symm_apply x).symm

private theorem exists_equivalence :
    ∃ E : (J).Space ≃ₗᵢ[ℂ] (F).Space, ∀ g x, E ((J).action g x) = (F).action g (E x) := by
  obtain ⟨a, ha⟩ := (B).fullLeviRefinement_equivalence d.refiningExponent (Q) d.onLevi
    d.leviExponent (I) (.refl ℂ _) (fun _ _ => rfl)
  let b := normalizedInductionCongr d.refined_split d.refined_nilradical (σ) (ξ)
  have hb := normalizedInductionCongr_intertwines d.refined_split d.refined_nilradical (σ) (ξ)
  obtain ⟨e, he⟩ := d.refined_coefficient
  suffices ∀ η : d.fullParabolic.ComplexDual, η = d.fullExponent →
      ∃ c : (d.fullParabolic.normalizedInduction (sameLeviCoefficient d.refined_split (σ)) η).Space ≃ₗᵢ[ℂ]
        (F).Space, ∀ g x, c ((d.fullParabolic.normalizedInduction
          (sameLeviCoefficient d.refined_split (σ)) η).action g x) = (F).action g (c x) by
    obtain ⟨c, hc⟩ := this _ d.refined_parameter
    refine ⟨(a.trans b).trans c, fun g x => ?_⟩
    exact (congrArg (fun y => c (b y)) (ha g x)).trans
      ((congrArg c (hb g (a x))).trans (hc g (b (a x))))
  rintro _ rfl
  exact ⟨d.fullParabolic.normalizedInductionCoeffEquiv d.fullExponent e he,
    d.fullParabolic.normalizedInductionCoeffEquiv_intertwines d.fullExponent e he⟩

/-- The isometric intertwiner from induction in stages to the chosen principal series. -/
def principalEquivalence : (J).Space ≃ₗᵢ[ℂ] (F).Space := d.exists_equivalence.choose

theorem principalEquivalence_intertwines (g : G) (x : (J).Space) :
    d.principalEquivalence ((J).action g x) = (F).action g (d.principalEquivalence x) :=
  d.exists_equivalence.choose_spec g x

theorem inStages_equivalent : (J).IsEquivalent (F) :=
  ⟨d.principalEquivalence.toContinuousLinearEquiv, d.principalEquivalence_intertwines⟩

end CuspidalInductionStages

namespace CuspidalInductionSummands

variable {δ₁ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup}
  {d : CuspidalInductionStages P δ₁ ν} (S : CuspidalInductionSummands d)

local notation "B" => d.refiningParabolic
local notation "I" => normalizedInduction d.leviParabolic d.onLevi d.leviExponent
local notation "J" => normalizedInduction (B) (HilbertRepresentation.restrictToZeroLevi (B) (I))
  d.refiningExponent
local notation "F" => normalizedInduction d.fullParabolic d.onFull d.fullExponent

/-- The irreducible summands in the full Levi yield orthogonal summands of the
principal series, with algebraic sum the whole Hilbert space. -/
theorem exists_induced_embeddings :
    ∃ e : ∀ i, (S.induce i).Space →ₗᵢ[ℂ] (F).Space,
      (∀ i g x, e i ((S.induce i).action g x) = (F).action g (e i x)) ∧
      (∀ i j, i ≠ j → ∀ (x : (S.induce i).Space) (y : (S.induce j).Space),
        inner ℂ (e i x) (e j y) = 0) ∧
      (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤ := by
  let pieces := fun i => (S.representation i).restrictToZeroLevi (B)
  let σ := (I).restrictToZeroLevi (B)
  let inclusion : (B).zeroLeviSubgroup →* (B).leviSubgroup := Subgroup.inclusion fun _ h => h.1
  have hspan := exists_eq_sum_of_iSup_range_eq_top (π := I) (τ := S.representation)
    S.embedding S.spans
  obtain ⟨j, hj, ho, hs⟩ := (B).normalizedInduction_orthogonalSum d.refiningExponent
    (σ := σ) pieces S.embedding (fun i m => S.intertwines i (inclusion m)) S.orthogonal hspan
  let E := d.principalEquivalence
  let e (i : Fin S.count) : (S.induce i).Space →ₗᵢ[ℂ] (F).Space := E.toLinearIsometry.comp (j i)
  refine ⟨e, fun i g x => ?_, fun i k h x y => ?_, top_unique ?_⟩
  · exact (congrArg E (hj i g x)).trans (d.principalEquivalence_intertwines g (j i x))
  · exact (E.inner_map_map (j i x) (j k y)).trans (ho i k h x y)
  · intro y _
    obtain ⟨x, hx⟩ := hs (E.symm y)
    have he : ∑ i, e i (x i) = y := by
      change ∑ i, E (j i (x i)) = y
      rw [← map_sum]
      exact (congrArg E hx).trans (E.apply_symm_apply y)
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨x i, rfl⟩

/-- The full Levi acts unitarily since the split factor acts trivially and the
zero group acts unitarily by temperedness. -/
theorem isUnitary (i : Fin S.count) : (S.representation i).IsUnitary := by
  obtain ⟨_, _, ht⟩ := S.tempered i
  intro g x y
  have hm : ((B).zeroLeviPart g).val ∈ (B).leviGroup.zeroGroup.map (B).leviSubgroup.subtype :=
    d.leviZeroGroup.ge ((B).zeroLeviPart g).prop
  obtain ⟨m, hm, he⟩ := hm
  have hg : m * (B).splitPartExp ((B).splitCoord g) = g := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, show m.val = _ from he, zeroLeviPart_mul_splitPartExp]
  conv_lhs => rw [← hg, map_mul]
  change inner ℂ ((S.representation i).action m
    ((S.representation i).action ((B).splitPartExp ((B).splitCoord g)) x))
    ((S.representation i).action m
    ((S.representation i).action ((B).splitPartExp ((B).splitCoord g)) y)) = _
  rw [S.trivialSplitAction, S.trivialSplitAction]
  exact ht.1 ⟨m, hm⟩ x y

end CuspidalInductionSummands

end Langlands.RealReductive
