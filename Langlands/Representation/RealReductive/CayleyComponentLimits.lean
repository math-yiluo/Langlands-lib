import Langlands.Representation.RealReductive.CayleyNormOneReduction
import Langlands.Representation.RealReductive.OrthogonalSumRestriction
import Langlands.Representation.RealReductive.IdentityComponentCompactCartan

/-! # From limits on the identity component to transformed induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "H" => Subgroup.connectedComponentOfOne G

namespace RealReductiveGroup

/-- A limit on the identity component whose singular reflections are all
unrealized in the full group. -/
def IsFineComponentLimit (R : RealReductiveGroup A G) (τ : HilbertRepresentation.{v,w} H) : Prop :=
  ∃ (t : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)),
    R.identityComponent.IsLimitOfDiscreteSeries t lam Δ τ ∧
    ∀ α, R.identityComponent.IsRoot t α → R.identityComponent.rootPairing t lam α = 0 →
      ¬ R.identityComponent.IsRealizedReflection R t α

variable {τ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)}

/-- An unrealized singular reflection must be in a noncompact root. -/
theorem IsFineComponentLimit.exists_nondegenerate (hf : R.IsFineComponentLimit τ) :
    ∃ (t : LieSubalgebra ℝ R.identityComponent.lieAlgebra) (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)),
      R.identityComponent.IsLimitOfDiscreteSeries t lam Δ τ ∧
      R.identityComponent.IsNondegenerateParameter t lam Δ ∧
      ∀ α, R.identityComponent.IsRoot t α → R.identityComponent.rootPairing t lam α = 0 →
        ¬ R.identityComponent.IsRealizedReflection R t α := by
  obtain ⟨t,lam,Δ,hl,hf⟩ := hf
  refine ⟨t,lam,Δ,hl,?_,hf⟩
  intro α _ hc hz
  exact hf α hc.1 hz ⟨R.compactRootReflectionInFullGroup hl.1 hc,
    R.compactRootReflectionInFullGroup_spec hl.1 hc⟩

theorem IsFineComponentLimit.hasCompactCartan (hf : R.IsFineComponentLimit τ) :
    R.HasCompactCartan := by
  obtain ⟨t,_,_,hl,_⟩ := hf
  have ht := hl.1
  have : t.IsCartanSubalgebra := ht.1
  refine ⟨t.map R.identityComponentLieAlgEquiv.toLieHom,
    LieSubalgebra.isCartanSubalgebra_map R.identityComponentLieAlgEquiv t,?_⟩
  rintro _ ⟨X,hX,rfl⟩
  exact R.mem_realKAlgebra.mpr (R.identityComponent.mem_realKAlgebra.mp (ht.2 hX))

variable {π : HilbertRepresentation.{v,w} G}

set_option maxHeartbeats 1000000 in
/-- Each term gives a closed invariant subspace with its original limit
parameter. Orthogonality and surjectivity give the internal direct sum. -/
theorem isFineLimit_of_restrict_sum (hi : π.IsIrreducible) {n : ℕ}
    {δ : Fin n → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)}
    (hs : (π.restrict H).IsOrthogonalSumOf δ) (hf : ∀ a, R.IsFineComponentLimit (δ a)) :
    R.IsFineLimit π := by
  obtain ⟨j,hj,ho,hsum⟩ := hs
  let V (a : Fin n) : Submodule ℂ π.Space := LinearMap.range (j a).toLinearMap
  have hc (a : Fin n) : IsClosed (V a : Set π.Space) :=
    (j a).isometry.isClosedEmbedding.isClosed_range
  have hv (a : Fin n) : ∀ g ∈ H, ∀ x ∈ V a, π.action g x ∈ V a := by
    rintro g hg _ ⟨y,rfl⟩
    exact ⟨_,(hj a).2 ⟨g,hg⟩ y⟩
  have he (a : Fin n) : (δ a).IsEquivalent (π.subrepresentation H (V a) (hc a) (hv a)) := by
    refine ⟨(j a).equivRange.toContinuousLinearEquiv,fun g x => ?_⟩
    apply Subtype.ext
    exact (hj a).2 g x
  have horth : OrthogonalFamily ℂ (fun a => V a) (fun a => (V a).subtypeₗᵢ) := by
    rintro a b hab ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    exact ho a b hab x y
  have hspan : (⨆ a, V a) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y,rfl⟩ := hsum x
    exact Submodule.sum_mem _ fun a _ => (le_iSup V a) (show j a (y a) ∈ V a from ⟨_,rfl⟩)
  refine ⟨⟨hi,n,V,DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    horth.independent hspan,fun a => ?_⟩,?_⟩
  · obtain ⟨t,lam,Δ,hl,hn,_⟩ := (hf a).exists_nondegenerate
    exact ⟨hc a,hv a,t,lam,Δ,R.identityComponent.isLimitOfDiscreteSeries_of_equivalent hl (he a),hn⟩
  · have : Nontrivial π.Space := hi.1
    obtain ⟨a,ha⟩ : ∃ a, V a ≠ ⊥ := by
      by_contra! hz
      simp [hz] at hspan
    obtain ⟨t,lam,Δ,hl,hn,hr⟩ := (hf a).exists_nondegenerate
    exact ⟨V a,hc a,hv a,t,lam,Δ,ha,R.identityComponent.isLimitOfDiscreteSeries_of_equivalent hl
      (he a),hn,hr⟩

/-- Every irreducible summand on the full group is a fine limit if the
restricted representation is a finite orthogonal sum of fine component limits. -/
theorem exists_fine_limits_of_restrict_sum {ρ : HilbertRepresentation.{v,z} G}
    (hu : ρ.IsUnitary) {ι : Type i} [Fintype ι]
    {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)}
    (hs : (ρ.restrict H).IsOrthogonalSumOf δ) (hf : ∀ a, R.IsFineComponentLimit (δ a)) :
    ∃ (n : ℕ) (σ : Fin n → HilbertRepresentation.{v,w} G), ρ.IsOrthogonalSumOf σ ∧
      ∀ a, R.IsFineLimit (σ a) ∧ (σ a).IsUnitary := by
  obtain ⟨n,σ,_,hσ,hres⟩ := HilbertRepresentation.exists_isOrthogonalSumOf_of_restrict hu hs
  refine ⟨n,σ,hσ,fun a => ?_⟩
  obtain ⟨_,hj,_,_⟩ := hσ
  obtain ⟨hU,_,f,hf'⟩ := hres a
  exact ⟨isFineLimit_of_restrict_sum (hj a).1 hf' (fun b => hf (f b)),hU⟩

end RealReductiveGroup

namespace ParabolicPair
variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

set_option maxHeartbeats 1000000 in
/-- Realize a specified finite sum of fine limits as a sum of inductions
on a possibly disconnected group of inner type. -/
theorem hasFineInductionSum_of_fineLimits (hI : R.IsInnerType) (ht : R.HasCompactCartan)
    (hu : (P.normalizedInduction σ ν).IsUnitary) {n : ℕ}
    (τ : Fin n → HilbertRepresentation.{v,w} G)
    (hs : (P.normalizedInduction σ ν).IsOrthogonalSumOf τ)
    (hf : ∀ a, R.IsFineLimit (τ a) ∧ (τ a).IsUnitary) : P.HasFineInductionSum σ ν n := by
  obtain ⟨h₀,Q,hc,_,hQ⟩ := ht.exists_cuspidal_fullLevi hI
  let δ (a : Fin n) := Q.fullLeviCoefficient hQ h₀ (τ a)
  have hδ (a : Fin n) : (δ a).IsUnitary := Q.isUnitary_fullLeviCoefficient hQ h₀ (hf a).2
  refine ⟨fun _ => Q,δ,fun _ => 0,hu,?_,?_⟩
  · refine hs.of_summandIsometries (fun a => (Q.fullLeviInductionEquiv (δ a) 0 hQ (hδ a)).symm) ?_
    intro a g x
    exact Q.fullLeviInductionEquiv_symm_action (δ a) 0 hQ (hδ a) ((R.fullSliceEquiv h₀).symm g) x
  · intro a
    have hl := Q.isFineLimit_fullLeviCoefficient hQ h₀ (hf a).1
    exact ⟨⟨⟨hc,.inr ⟨hl.1,hδ a⟩⟩,.inr hl⟩,fun _ => rfl⟩

variable {ι : Type i} [Fintype ι]
  {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)}

/-- A decomposition on the identity component alone suffices, provided
singular reflections are excluded in the entire ambient group. -/
theorem exists_fineInductionSum_of_componentLimits (hI : R.IsInnerType)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hs : ((P.normalizedInduction σ ν).restrict H).IsOrthogonalSumOf δ)
    (hf : ∀ a, R.IsFineComponentLimit (δ a)) : ∃ n, P.HasFineInductionSum σ ν n := by
  have hπ := P.isUnitary_normalizedInduction σ ν hI hu hν
  obtain ⟨n,τ,hτ,hlim⟩ := RealReductiveGroup.exists_fine_limits_of_restrict_sum hπ hs hf
  refine ⟨n,P.hasFineInductionSum_of_fineLimits σ ν hI ?_ hπ τ hτ hlim⟩
  have : Nontrivial σ.Space := hi.1
  have := P.nontrivial_normalizedInduction σ ν
  obtain ⟨x,hx⟩ := exists_ne (0 : (P.normalizedInduction σ ν).Space)
  obtain ⟨j,_,_,hsum⟩ := hs
  obtain ⟨y,hy⟩ := hsum x
  by_cases h : Nonempty ι
  · exact (hf h.some).hasCompactCartan
  have : IsEmpty ι := not_nonempty_iff.mp h
  change ∑ a, j a (y a) = x at hy
  exact (hx (hy.symm.trans (Finset.sum_of_isEmpty _))).elim

/-- Recover the full singular coroot witnesses from a decomposition on the
identity component without choosing a component extension of any limit. -/
theorem hasCayleyDecomposition_of_componentLimits (hR : R.IsConnectedRealPoints)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hs : ((P.normalizedInduction σ ν).restrict H).IsOrthogonalSumOf δ)
    (hf : ∀ a, R.IsFineComponentLimit (δ a)) : P.HasCayleyDecomposition σ ν :=
  (P.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
    (P.exists_fineInductionSum_of_componentLimits σ ν (connectedRealPointsInnerType _ _ R hR)
      hi hu hν hs hf)

end ParabolicPair
end Langlands.RealReductive
