import Langlands.Representation.RealReductive.CayleyConnectedFamily
import Langlands.Representation.RealReductive.CayleyComponentCount
import Langlands.Representation.RealReductive.OrthogonalSumIndexCount

/-! # Counting limits from coroot families on the identity component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 3000000

/-- At a given compact vector exclude reflections in vanishing roots
on compact Cartans through the vector, using the entire group. -/
def RealReductiveGroup.HasNoRealizedSingularReflection (R : RealReductiveGroup A G) (x : A) : Prop :=
  ∀ (t : LieSubalgebra ℝ R.identityComponent.lieAlgebra), R.identityComponent.IsCompactCartan t →
    ∀ X : t, ((X : R.identityComponent.lieAlgebra) : A) = x →
    ∀ α, R.identityComponent.IsRoot t α → α X = 0 → ¬ R.identityComponent.IsRealizedReflection R t α

namespace ParabolicPair
variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent
local notation "Q" => P.componentPair

/-- Each discrete series constituent of the restricted coefficient has a
full family, with parity, series vector and full-group reflection test. -/
def HasComponentCorootFamilies (m : ℕ) : Prop :=
  ∀ τ : HilbertRepresentation.{v,w} (Q).zeroLeviSubgroup, P.IsComponentConstituent σ τ →
    (Q).zeroLevi.IsIrreducibleDiscreteSeries τ → τ.IsUnitary →
    ∃ F : (D).CorootFamily m, F.SupportsSeries Q τ ∧
      R.HasNoRealizedSingularReflection ((F.X : (D).lieAlgebra) : A)

/-- At zero exponent each such component induction supplies exactly the
power of two terms, all fine with respect to the full ambient group. -/
theorem HasComponentCorootFamilies.limits (h : P.HasComponentCorootFamilies σ (n+1))
    (τ : HilbertRepresentation.{v,w} (Q).zeroLeviSubgroup) (ht : P.IsComponentConstituent σ τ)
    (hd : (Q).zeroLevi.IsIrreducibleDiscreteSeries τ) (hu : τ.IsUnitary) :
    ∃ δ : Fin (2 ^ (n+1)) → HilbertRepresentation.{v,w} H,
      ((Q).normalizedInduction τ 0).IsOrthogonalSumOf δ ∧ ∀ a, R.IsFineComponentLimit (δ a) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨F,⟨hQ,hv,hx⟩,hf⟩ := h τ ht hd hu
  obtain ⟨t,p,⟨hc,_,_,δ,hδ,hl⟩,he⟩ :=
    CorootFamily.hasLimitSumAt.{u,v,w,w} F Q hQ τ hd hv hx
  refine ⟨δ,hδ,fun a => ?_⟩
  obtain ⟨Δ,hΔ⟩ := (hl a).2
  refine ⟨t,p,Δ,hΔ,fun α ha hz => hf t hc _ he α ha ?_⟩
  rw [(D).rootPairing_eq_im_apply_corootVector t hc.1] at hz
  exact Complex.ext ((compactCartanRootNegation D t hc α ha).1 _) hz

open private unitary_of_zeroLevi_discreteSeries from
  Langlands.Representation.RealReductive.ComponentInductionSum

/-- A restriction of length `k` gives `k * 2^(n+1)` component limits.
Divide the resulting lower bound on the full length by the component index. -/
theorem exists_fineInductionSum_of_componentCorootFamilies (hI : R.IsInnerType)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (h : P.HasComponentCorootFamilies σ (n+1)) :
    ∃ m, P.HasFineInductionSum σ 0 m ∧ 2 ^ (n+1) ≤ m * (H).index := by
  obtain ⟨k,τ,hs,hτ⟩ := P.exists_discreteSeries_componentCoefficient σ hd
  have hc (a : Fin k) : P.IsComponentConstituent σ (τ a) := by
    obtain ⟨j,hj,_,_⟩ := hs
    exact ⟨(hj a).1,j a,(hj a).2⟩
  choose δ hδ hf using fun a => h.limits P σ (τ a) (hc a) (hτ a).1 (hτ a).2
  have hu := unitary_of_zeroLevi_discreteSeries P σ hd
  have hr := P.restrict_normalizedInduction_isOrthogonalSumOf σ 0 hI hu
    (κ := fun _ => Fin (2 ^ (n+1))) (δ := δ) hs hδ
  obtain ⟨m,hm⟩ := P.exists_fineInductionSum_of_componentLimits σ 0 hI hd.1 hu
    (fun _ => rfl) hr (fun i => hf i.1 i.2)
  refine ⟨m,hm,?_⟩
  have hk : 0 < k := by
    by_contra! hk
    obtain ⟨j,_,_,hsum⟩ := hs
    let : Nontrivial σ.Space := hd.1.1
    obtain ⟨x,hx⟩ := exists_ne (0 : σ.Space)
    obtain ⟨y,hy⟩ := hsum x
    let : IsEmpty (Fin k) := ⟨fun a => (Nat.not_lt_zero a.val) (a.isLt.trans_le hk)⟩
    exact hx (hy.symm.trans (Finset.sum_of_isEmpty _))
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨_,_,_,hπ,hfull,_⟩ := hm
  have hcard := hfull.card_restrict_le_mul_index hπ hr
  simp [Fintype.card_sigma] at hcard
  exact (Nat.le_mul_of_pos_left _ hk).trans hcard

/-- Coarsen and lift when the inner exponent vanishes. The component index
accounts for the possible loss of length on returning to the zero Levi. -/
theorem hasCayleyDecomposition_of_zeroLeviComponentCorootFamilies
    (S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hc : S.IsCuspidal) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hz : P.zeroLeviParabolicInnerParameter S hle ν = 0)
    (hf : (P.zeroLeviParabolic S hle).HasComponentCorootFamilies
      (P.zeroLeviParabolicCoefficient S hle ρ) (n+1))
    (hb : P.leviSubgroup = ⊤ ∨ (Module.finrank ℂ (S.normalizedInduction ρ ν).commutant - 1) *
      (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup).index < 2 ^ (n+1)) :
    S.HasCayleyDecomposition ρ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  have hs : S.IsBasicData ρ ν := ⟨hc,.inl hd⟩
  let X := Submodule.inclusion hle P.regularElement
  obtain ⟨Y,hY,ho⟩ := S.exists_lexRegular X
  let T := S.withRegular Y hY
  have hclosed : ∀ γ ∈ T.positiveRoots, 0 ≤ γ X := by
    intro γ hg
    exact ((ho γ hg.1).mp hg.2).elim LT.lt.le (fun h => h.1.ge)
  obtain ⟨m,hm,hcount⟩ := (P.zeroLeviParabolic T hle).exists_fineInductionSum_of_componentCorootFamilies
    (P.zeroLeviParabolicCoefficient T hle ρ) hJ (P.zeroLeviParabolicCoefficient_discreteSeries T hle ρ hd) hf
  have hinner : (P.zeroLeviParabolic T hle).HasFineInductionSum (P.zeroLeviParabolicCoefficient T hle ρ)
      (P.zeroLeviParabolicInnerParameter T hle ν) m := by
    rw [show P.zeroLeviParabolicInnerParameter T hle ν = 0 from hz]
    exact hm
  refine (S.hasCayleyDecomposition_iff_exists_fineInductionSum ρ ν hR).mpr
    ⟨m,S.hasFineInductionSum_of_withRegular ρ ν Y hY hR hs hν
      (P.hasFineInductionSum_of_zeroLeviParabolic T hle ρ ν hI hd.1 hs.isUnitary hν hclosed hinner ?_)⟩
  refine hb.imp_right fun h => (S.finrank_commutant_withRegular ρ ν Y hY hR hs hν).le.trans ?_
  by_contra! hlt
  exact (h.not_ge (hcount.trans (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hlt))))
end ParabolicPair
end Langlands.RealReductive
