import Langlands.Representation.RealReductive.ComponentExtensionInduction
import Langlands.Representation.RealReductive.CayleyWallFamily

/-! # Doubling a connected parabolic sum at an outer Cayley wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
universe u v w i j k l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviExtensionSign hh ht Q hQ
set_option maxHeartbeats 2600000

/-- The outer coroot sign belongs to the compact Levi of every parabolic
pair in the zero Levi. -/
def innerWallSign (B : ParabolicPair Q.zeroLevi) : B.compactLevi := by
  have hk : C.wallLeviSign hh ht Q hQ ∈ Q.zeroLevi.maximalCompact := by
    rw [Q.zeroLevi_maximalCompact]
    exact R.maximalCompact.pow_mem C.reflectionRepresentative_mem_maximalCompact 2
  refine ⟨⟨C.wallLeviSign hh ht Q hQ,hk⟩,B.mem_zeroLeviSubgroup_of_mem_inducing hk
    (B.leviSubgroup_le_inducingSubgroup ?_)⟩
  apply B.toUnits_mem_leviUnits_iff.mp
  exact ⟨⟨_,rfl⟩,fun X hX => Q.zeroLevi.commute_toUnits_of_mem_center
    (C.wallLeviSign_mem_center hh ht Q hQ) ⟨X,B.splitPart_le hX⟩⟩

variable [ConnectedSpace G] (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (τ : HilbertRepresentation.{v,k} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
  {ι : Type j} [Fintype ι] {b : ℂ}
  {δ : ι → HilbertRepresentation.{v,i} (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup)}
  (S : ι → Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ))
  (lam : ι → C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)
local notation "Δ" => fun a => ((insert β (S a) : Finset _) : Set (T →ₗ[ℝ] ℂ))
local notation "B" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "m" => C.innerWallSign hh ht Q hQ B
local notation "I₀" => ParabolicPair.normalizedInduction (ParabolicPair.componentPair B) τ ν₀

/-- An inner decomposition into connected limits with a common residual
sign yields two adjacent limits per summand after induction in stages. -/
theorem exists_adjacentSum_of_innerInduction (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hm : (B).IsComponentExtensionInduction σ₀ τ hU m (c).property b)
    (hs : (I₀).IsOrthogonalSumOf δ)
    (hw : ∀ a, C.IsConnectedWallTerm hh Q hQ (S a) (lam a) b (δ a)) :
    ∃ ρ : (Σ _ : ι, Bool) → HilbertRepresentation.{v,l} G,
      (P.normalizedInduction σ ν).IsOrthogonalSumOf ρ ∧
      ∀ p, R.IsLimitOfDiscreteSeries T (lam p.1)
        (if p.2 then (Δ) p.1 else reversePositiveRoot ((Δ) p.1) β) (ρ p) ∧
        R.IsFineLimit (ρ p) ∧ (ρ p).IsUnitary := by
  let := C.wallLeviExtension_finite hh ht Q hQ
  let := Fintype.ofFinite (M ⧸ C.wallLeviExtension hh ht Q hQ)
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  have hu' : (σ₀).IsUnitary := fun g => hu (Q.zeroLeviParabolicCoefficientEquiv P hle g)
  have hν' : ∀ X, ((ν₀) X).re = 0 := fun X => hν (Submodule.inclusion inf_le_left X)
  have hm' := (B).scalarExtensionInduction_of_extension σ₀ ν₀ hI hu' τ hν' hU c m b rfl
    (C.wallLeviSign_mem_center hh ht Q hQ)
    (HilbertRepresentation.exists_factor_of_mem_sup_involution H
      (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ)) hm
  obtain ⟨ρ,hρ,hlim⟩ := C.exists_adjacentSum_of_connectedWallTerms.{u,v,max v k,i,j,max v w,l}
    hh ht Q hQ S lam hα hR hm' hs hw
  have e' := Q.exists_zeroLeviParabolicInductionEquivalence P hle σ ν hclosed
  rw [show Q.zeroLeviParabolicOuterParameter P hle ν = 0 from LinearMap.ext hz] at e'
  obtain ⟨e,he⟩ := e'
  refine ⟨ρ,hρ.of_ambientIsometry e.symm ?_,hlim⟩
  intro g x
  apply e.injective
  rw [LinearIsometryEquiv.apply_symm_apply,he,LinearIsometryEquiv.apply_symm_apply]

/-- The resulting fine induction sum has twice the number of inner summands. -/
theorem hasFineInductionSum_of_innerInduction (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hm : (B).IsComponentExtensionInduction σ₀ τ hU m (c).property b)
    (hs : (I₀).IsOrthogonalSumOf δ)
    (hw : ∀ a, C.IsConnectedWallTerm hh Q hQ (S a) (lam a) b (δ a)) :
    P.HasFineInductionSum σ ν (2 * Fintype.card ι) := by
  obtain ⟨ρ,hρ,hlim⟩ := C.exists_adjacentSum_of_innerInduction.{u,v,w,i,j,k,w}
    hh ht Q hQ P hle σ ν τ S lam hα hR hu hν hclosed hz hm hs hw
  have hc : Fintype.card (Σ _ : ι, Bool) = 2 * Fintype.card ι := by
    simp [Fintype.card_sigma,Nat.mul_comm]
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hI := R.isInnerType_of_connectedSpace
  exact P.hasFineInductionSum_of_fineLimits σ ν hI ⟨_,ht⟩
    (P.isUnitary_normalizedInduction σ ν hI hu hν) (fun a => ρ (e a))
    (hρ.reindex e) (fun a => (hlim (e a)).2)

theorem hasCayleyDecomposition_of_innerInduction (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hm : (B).IsComponentExtensionInduction σ₀ τ hU m (c).property b)
    (hs : (I₀).IsOrthogonalSumOf δ)
    (hw : ∀ a, C.IsConnectedWallTerm hh Q hQ (S a) (lam a) b (δ a)) :
    P.HasCayleyDecomposition σ ν :=
  (P.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
    ⟨_,C.hasFineInductionSum_of_innerInduction hh ht Q hQ P hle σ ν τ S lam
      hα hR hu hν hclosed hz hm hs hw⟩

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
