import Langlands.Representation.RealReductive.CayleyConjugateSum
import Langlands.Representation.RealReductive.CayleySingleFlip
import Langlands.Representation.RealReductive.OrthogonalSubfamilyCount

/-! # A single generating family on the component pair -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent
local notation "Q" => P.componentPair
set_option maxHeartbeats 3000000
open private unitary_of_zeroLevi_discreteSeries from
  Langlands.Representation.RealReductive.ComponentInductionSum

/-- One component constituent inducing a sum of fine component limits suffices.
Its number of terms is bounded by the full length times the component index. -/
theorem exists_fineInductionSum_of_generatingLimits (ν : P.ComplexDual)
    (hI : R.IsInnerType) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    {τ : HilbertRepresentation.{v,w} P.componentPair.zeroLeviSubgroup}
    (ht : P.IsComponentConstituent σ τ) {ι : Type i} [Fintype ι]
    {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)}
    (hs : ((Q).normalizedInduction τ ν).IsOrthogonalSumOf δ) (hf : ∀ a, R.IsFineComponentLimit (δ a)) :
    ∃ m, P.HasFineInductionSum σ ν m ∧ Fintype.card ι ≤ m * (H).index := by
  have hu := unitary_of_zeroLevi_discreteSeries P σ hd
  have hg := ht.isGeneratingRestriction ν hI hd.1 hu
  have hπ := P.isUnitary_normalizedInduction σ ν hI hu hν
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := P.exists_componentInduction_sums σ ν hI hd hν
  obtain ⟨f,g,hδ⟩ := hg.hasConjugateSum hπ hs hr
  obtain ⟨m,hm⟩ := P.exists_fineInductionSum_of_componentLimits σ ν hI hd.1 hu hν hδ
    (fun a => (hf (f a)).conjNormal (g a))
  refine ⟨m,hm,?_⟩
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨_,_,_,_,hfull,_⟩ := hm
  obtain ⟨J,hJ,_⟩ := hg
  have he := hs.hasOrthogonalSubfamily_of_embedding (π := (P.normalizedInduction σ ν).restrict H) J hJ
  simpa using hfull.card_subfamily_le_mul_index hπ he

/-- A compatible full family for a single discrete series constituent of the
component coefficient with no single sign change realized in the ambient group. -/
def HasGeneratingCorootFamily (m : ℕ) : Prop :=
  ∃ τ : HilbertRepresentation.{v,w} (Q).zeroLeviSubgroup, P.IsComponentConstituent σ τ ∧
    (Q).zeroLevi.IsIrreducibleDiscreteSeries τ ∧ ∃ F : (D).CorootFamily m,
      F.SupportsSeries Q τ ∧ ∀ i g, ¬ F.IsSingleFlip R i g

theorem exists_fineInductionSum_of_generatingCorootFamily (hI : R.IsInnerType)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (h : P.HasGeneratingCorootFamily σ (n+1)) :
    ∃ m, P.HasFineInductionSum σ 0 m ∧ 2 ^ (n+1) ≤ m * (H).index := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨τ,ht,hdτ,F,⟨hQ,hv,hx⟩,hflip⟩ := h
  have hf := F.noRealizedSingularReflection_iff.mpr hflip
  obtain ⟨t,p,⟨hc,_,_,δ,hδ,hl⟩,he⟩ :=
    CorootFamily.hasLimitSumAt.{u,v,w,w} F Q hQ τ hdτ hv hx
  have hlim (a) : R.IsFineComponentLimit (δ a) := by
    obtain ⟨Δ,hΔ⟩ := (hl a).2
    refine ⟨t,p,Δ,hΔ,fun α ha hz => hf t hc _ he α ha ?_⟩
    rw [(D).rootPairing_eq_im_apply_corootVector t hc.1] at hz
    exact Complex.ext ((compactCartanRootNegation D t hc α ha).1 _) hz
  simpa using P.exists_fineInductionSum_of_generatingLimits σ 0 hI hd (fun _ => rfl) ht hδ hlim

/-- Apply the generating family criterion inside a coarsening and return to
the original parabolic chamber. -/
theorem hasCayleyDecomposition_of_zeroLeviGeneratingCorootFamily
    (S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hc : S.IsCuspidal) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hz : P.zeroLeviParabolicInnerParameter S hle ν = 0)
    (hf : (P.zeroLeviParabolic S hle).HasGeneratingCorootFamily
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
  obtain ⟨m,hm,hcount⟩ := (P.zeroLeviParabolic T hle).exists_fineInductionSum_of_generatingCorootFamily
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
end Langlands.RealReductive.ParabolicPair
