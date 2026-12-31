import Langlands.Representation.RealReductive.CayleyComponentGeneration
import Langlands.Representation.RealReductive.CayleyComponentLimits
import Langlands.Representation.RealReductive.IdentityComponentLimitConjugation
import Langlands.Representation.RealReductive.CayleyLeviRepresentation

/-! # Conjugates of the summands of a generating restriction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
namespace Langlands.RealReductive
universe u v w z i k l r
set_option maxHeartbeats 1200000
namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [H.Normal] {π : HilbertRepresentation.{v,z} G}
  {ρ : HilbertRepresentation.{v,l} H} {ι : Type i} [Fintype ι]
  {δ : ι → HilbertRepresentation.{v,w} H} {κ : Type k} [Fintype κ]

/-- A decomposition of the restriction with a specified indexing type, using
ambient conjugates of the given subgroup representations, possibly repeatedly. -/
def HasConjugateSum (π : HilbertRepresentation.{v,z} G) (δ : ι → HilbertRepresentation.{v,w} H)
    (κ : Type k) [Fintype κ] : Prop :=
  ∃ (f : κ → ι) (g : κ → G), (π.restrict H).IsOrthogonalSumOf (fun b => (δ (f b)).conjNormal (g b))

private theorem exists_conjugate_equiv (hu : π.IsUnitary) (hg : π.IsGeneratingRestriction ρ)
    (hs : ρ.IsOrthogonalSumOf δ) {τ : HilbertRepresentation.{v,r} H} (hi : τ.IsIrreducible)
    (b : τ.Space →ₗᵢ[ℂ] π.Space) (hb : ∀ (h : H) y, b (τ.action h y) = π.action h (b y)) :
    ∃ (a : ι) (g : G) (e : ((δ a).conjNormal g).Space ≃ₗᵢ[ℂ] τ.Space),
      ∀ h x, e (((δ a).conjNormal g).action h x) = τ.action h (e x) := by
  obtain ⟨J,hJ,hspan⟩ := hg
  obtain ⟨j,hj,_,hsurj⟩ := hs
  let A (a : ι) := J.comp (j a)
  have hA (a : ι) (h : H) (x : (δ a).Space) : A a ((δ a).action h x) = π.action h (A a x) :=
    (congrArg J ((hj a).2 h x)).trans (hJ h _)
  let D := b.toContinuousLinearMap.adjoint
  have hn : ∃ (a : ι) (g : G) (x : (δ a).Space), D (π.action g⁻¹ (A a x)) ≠ 0 := by
    by_contra! hz
    have hker : LinearMap.ker D.toLinearMap = ⊤ := by
      apply hspan
      intro g x
      obtain ⟨y,rfl⟩ := hsurj x
      change D (π.action g (J (∑ a, j a (y a)))) = 0
      rw [map_sum,map_sum,map_sum]
      apply Finset.sum_eq_zero
      intro a _
      have hh := hz a g⁻¹ (y a)
      rw [inv_inv] at hh
      exact hh
    let := hi.1
    obtain ⟨y,hy⟩ := exists_ne (0 : τ.Space)
    have h : D (b y) = 0 := (LinearMap.mem_ker.mp (show b y ∈ LinearMap.ker D.toLinearMap by rw [hker]; trivial))
    exact hy ((DFunLike.congr_fun b.adjoint_comp_self y).symm.trans h)
  obtain ⟨a,g,x,hx⟩ := hn
  have hu' : (π.restrict H).IsUnitary := fun h => hu h
  have ht := isUnitary_of_isometricEmbedding b hb hu'
  have hd := isUnitary_of_isometricEmbedding (A a) (hA a) hu'
  have hp := adjoint_mem_boundedIntertwiners τ.action (π.restrict H).action ht hu'
    ⟨b.toContinuousLinearMap,hb⟩
  let T := D.comp ((π.action g⁻¹).comp (A a).toContinuousLinearMap)
  have hT : T ∈ boundedIntertwiners ((δ a).conjNormal g).action τ.action := by
    intro h y
    change D (π.action g⁻¹ (A a ((δ a).action (MulAut.conjNormal g h) y))) = _
    rw [hA]
    refine Eq.trans ?_ (hp h (π.action g⁻¹ (A a y)))
    change D ((π.action g⁻¹ * π.action (g * (h : G) * g⁻¹)) (A a y)) =
      D ((π.action h * π.action g⁻¹) (A a y))
    rw [← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_left]
  exact ⟨a,g,exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner _ _
    (fun h => hd (MulAut.conjNormal g h)) ht ((δ a).isIrreducible_conjNormal g (hj a).1)
    hi ⟨T,hT⟩ (fun h => hx (DFunLike.congr_fun h x))⟩

/-- The models for the entire restriction may be taken from the generating
summands and their conjugates, retaining the original index type. -/
theorem IsGeneratingRestriction.hasConjugateSum (hg : π.IsGeneratingRestriction ρ)
    (hu : π.IsUnitary) (hs : ρ.IsOrthogonalSumOf δ)
    {τ : κ → HilbertRepresentation.{v,r} H} (hr : (π.restrict H).IsOrthogonalSumOf τ) :
    π.HasConjugateSum δ κ := by
  obtain ⟨b,hb,_,_⟩ := id hr
  choose f g e he using fun a => exists_conjugate_equiv hu hg hs (hb a).1 (b a) (hb a).2
  exact ⟨f,g,hr.of_summandIsometries e he⟩
end HilbertRepresentation

namespace RealReductiveGroup
attribute [local instance] connectedComponentNormal
attribute [local instance 100] LieRing.ofAssociativeRing
open private corootVector_identityComponentCartanConjForms from
  Langlands.Representation.RealReductive.IdentityComponentCartanConjugation
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "S" => R.identityComponent
local notation "H" => Subgroup.connectedComponentOfOne G

/-- A realization of the transported reflection pulls back by conjugating
its representative in the full group. -/
theorem isRealizedReflection_of_identityComponentCartanConjForms (a : G) (ha : a ∈ R.maximalCompact)
    {t : LieSubalgebra ℝ R.identityComponent.lieAlgebra} (ht : (S).IsCompactCartan t) (α : t →ₗ[ℝ] ℂ)
    (hr : (S).IsRealizedReflection R (R.identityComponentConjCartan a t)
      (R.identityComponentCartanConjForms a t α)) : (S).IsRealizedReflection R t α := by
  obtain ⟨g,hg⟩ := hr
  refine ⟨a⁻¹ * (g * a),fun X => ?_⟩
  let e := R.identityComponentCartanConjEquiv a t
  have he : (S).rootReflection (R.identityComponentConjCartan a t)
      (R.identityComponentCartanConjForms a t α) (e X) = e ((S).rootReflection t α X) := by
    simp only [rootReflection_apply, corootVector_identityComponentCartanConjForms R a t ha ht,
      e, identityComponentCartanConjForms_apply, map_sub, map_smul]
  have h := hg (e X)
  rw [he,← R.ad_apply,coe_identityComponentCartanConjEquiv,coe_identityComponentAdjoint,
    coe_identityComponentCartanConjEquiv,coe_identityComponentAdjoint] at h
  rw [← R.ad_apply,R.ad_mul,R.ad_mul,h,← R.ad_mul,inv_mul_cancel,R.ad_one]

set_option maxHeartbeats 2800000 in
/-- Fineness with respect to the full group is constant on the conjugacy
orbit of a limit of the identity component. -/
theorem IsFineComponentLimit.conjNormal {δ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)}
    (hf : R.IsFineComponentLimit δ) (g : G) : R.IsFineComponentLimit (δ.conjNormal g) := by
  obtain ⟨s,hs⟩ := hf.hasCompactCartan
  have h₀ := R.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (R.lieSplitComponent_eq_bot_of_isCompactCartan hs)
  obtain ⟨t,lam,Δ,hl,hf⟩ := hf
  obtain ⟨k,hk⟩ := R.exists_equivalent_conjNormal_of_maximalCompact δ g
  let a : R.maximalCompact := k⁻¹
  have he : (δ.conjNormal (a : G)⁻¹).IsEquivalent (δ.conjNormal g) := by
    simpa only [Subgroup.coe_inv, inv_inv, a] using hk
  have hc := R.isLimitOfDiscreteSeries_identityComponentConj a t h₀ hl
  refine ⟨R.identityComponentConjCartan a t, R.identityComponentCartanConjForms a t lam,
    R.identityComponentCartanConjForms a t '' Δ, (S).isLimitOfDiscreteSeries_of_equivalent hc he,?_⟩
  intro β hb hz hr
  obtain ⟨α,rfl⟩ := (R.identityComponentCartanConjForms a t).surjective β
  have hz' := (R.rootPairing_identityComponentCartanConjForms a t a.property hl.1 lam α).symm.trans hz
  exact hf α ((R.isRoot_identityComponentCartanConjForms_iff a t α).mp hb) hz'
    (isRealizedReflection_of_identityComponentCartanConjForms (R := R) (a : G) a.property hl.1 α hr)

end RealReductiveGroup
end Langlands.RealReductive
