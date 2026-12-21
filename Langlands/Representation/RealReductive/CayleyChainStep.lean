import Langlands.Representation.RealReductive.CayleyChainTerminal
import Langlands.Representation.RealReductive.ComponentExtensionCriterion
import Langlands.Representation.RealReductive.ComponentInductionSum

/-! # The root parity and compact stabilizer tests for successive Cayley steps -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
open private unitary_of_zeroLevi_discreteSeries from
  Langlands.Representation.RealReductive.ComponentInductionSum
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
  [ConnectedSpace G] {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))
set_option maxHeartbeats 3200000

include ht in
/-- The residual sign only depends on the real coroot, even with other
singular roots present. -/
theorem coroot_parity_of_compactRegularWall (hw : R.IsCompactRegularWall S β lam) :
    4 ∣ C.negativeCorootRoots.ncard ∧ wallResidualSign S β lam = C.corootParitySign := by
  obtain ⟨ha,hs,hb,hd,hz,hi,hr⟩ := hw
  have hn : -β ∉ S := by
    obtain ⟨X,_,he⟩ := ha
    have hp : β ∈ R.positiveRootsOf T X := he ▸ (show β ∈ Δ from Finset.mem_insert_self _ _)
    intro hneg
    have hm : -β ∈ R.positiveRootsOf T X := he ▸ (show -β ∈ Δ from Finset.mem_insert_of_mem hneg)
    have hf := hm.2
    rw [LinearMap.neg_apply,Complex.neg_im] at hf
    exact (neg_neg_of_pos hp.2).not_gt hf
  obtain ⟨_,_,_,_,_,hlim⟩ := exists_adjacent_limits_simpleWallShift.{u,v,0}
    ht ha hs hd hz hi (fun hc => hr β hc hz)
  have ha' : R.IsPositiveSystem T ((insert (-β) S : Finset _) : Set _) := by
    have he : Δ \ {β} = (S : Set (T →ₗ[ℝ] ℂ)) := by
      ext γ
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,fun he => hb (he ▸ h)⟩⟩
    rw [Finset.coe_insert,← he]
    exact hlim.2.2.1
  have hz' : lam (R.compactCartanCorootGenerator β) = 0 := by
    apply Complex.ext
    · exact R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht ha hi _
    · rw [← R.compactCartanCorootEvaluation_eq_im_generator, R.compactCartanCorootEvaluation_apply,
        hz,mul_zero,Complex.zero_im]
  have hI := R.isInnerType_of_connectedSpace
  rw [corootParitySign, C.ncard_negativeCorootRoots hh, ← C.corootGenerator_inverseCayleyRoot hh ht,
    ncard_negative_coroot_roots hI ht hb hn ha ha', Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  exact ⟨dvd_mul_right _ _,wallResidualSign_eq_pow_paired hI ht hb hn ha ha' hz'⟩

variable (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "B" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "m" => C.innerWallSign hh ht Q hQ B
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviExtensionSign hh ht Q hQ
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra
  (Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h)

/-- Conditions on the inducing coefficient for an outer step, independent
of the chamber and of a choice of inner constituent. -/
def HasInnerWallTest : Prop :=
  (B).HasComponentStabilizerBound σ₀ U ∧
    ∃ z : σ.Space, z ≠ 0 ∧
      σ.action (Q.zeroLeviParabolicCoefficientEquiv P hle ((B).compactLeviToZeroLevi m)) z =
      C.corootParitySign • z

variable (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)

/-- Recognize the signed model for every embedded irreducible constituent. -/
theorem componentExtension_of_innerWallTest (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hw : R.IsCompactRegularWall S β lam)
    (htest : C.HasInnerWallTest hh ht Q hQ P hle σ) (hτ : (B).IsComponentConstituent σ₀ τ) :
    (B).IsComponentExtensionInduction σ₀ τ hU m (c).property (wallResidualSign S β lam) := by
  let : Finite (M ⧸ U) := C.wallLeviExtension_finite hh ht Q hQ
  have hd' := Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd
  have hu' := unitary_of_zeroLevi_discreteSeries B σ₀ hd'
  have hc : (B).compactLeviToZeroLevi m ∈ Subgroup.center (B).zeroLeviSubgroup := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Subtype.ext (Subgroup.mem_center_iff.mp (C.wallLeviSign_mem_center hh ht Q hQ) g.val)
  rw [(C.coroot_parity_of_compactRegularWall hh ht hw).2]
  exact (B).isComponentExtensionInduction_of_stabilizer σ₀ τ hU m (c).property C.corootParitySign
    (HilbertRepresentation.exists_factor_of_mem_sup_involution H
      (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ))
    hd'.1 hu' (central_action_of_eigenvector σ₀ hd'.1 hu' hc htest.2) htest.1 hτ

/-- Extend the chain when the inner chain is known for an embedded constituent. -/
theorem hasSignedCayleyChain_of_innerWallTest (hR : R.IsConnectedRealPoints)
    (hα : R.IsRealCartanRoot h α) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hw : R.IsCompactRegularWall S β lam) (htest : C.HasInnerWallTest hh ht Q hQ P hle σ)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasSignedCayleyChain τ ν₀ t₀ (L lam) n) :
    P.HasSignedCayleyChain σ ν T lam (n + 1) :=
  .step hR C hh hα ht Q hQ P hle σ ν τ (unitary_of_zeroLevi_discreteSeries P σ hd)
    hν hclosed hz S lam hw
    (C.componentExtension_of_innerWallTest hh ht Q hQ P hle σ τ hd hw htest hτ) hs

/-- Select a discrete-series constituent when the inner argument applies
to every such constituent. -/
theorem hasSignedCayleyChain_of_all_components (hR : R.IsConnectedRealPoints)
    (hα : R.IsRealCartanRoot h α) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hw : R.IsCompactRegularWall S β lam) (htest : C.HasInnerWallTest hh ht Q hQ P hle σ)
    {n : ℕ} (hs : ∀ δ : HilbertRepresentation.{v,w} (B).componentPair.zeroLeviSubgroup,
      (B).IsComponentConstituent σ₀ δ → (B).componentPair.zeroLevi.IsIrreducibleDiscreteSeries δ →
      δ.IsUnitary → (B).componentPair.HasSignedCayleyChain δ ν₀ t₀ (L lam) n) :
    P.HasSignedCayleyChain σ ν T lam (n + 1) := by
  obtain ⟨δ,hδ,hdδ,huδ⟩ := (B).exists_discreteSeries_componentConstituent σ₀
    (Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd)
  exact C.hasSignedCayleyChain_of_innerWallTest hh ht Q hQ P hle σ ν δ
    hR hα hd hν hclosed hz hw htest hδ (hs δ hδ hdδ huδ)

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
