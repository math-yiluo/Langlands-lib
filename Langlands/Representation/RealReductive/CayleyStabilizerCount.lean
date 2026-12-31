import Langlands.Representation.RealReductive.CayleyStabilizerCompression
import Langlands.Representation.RealReductive.CayleyRelativeGenerating

/-! # A stabilizer bound for the number of transformed inductions -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical InnerProductSpace Langlands.RealReductive
namespace Langlands.RealReductive
universe u v w z i k r l
set_option maxHeartbeats 3200000
namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H U : Subgroup G}
  [H.Normal] {π : HilbertRepresentation.{v,w} G} {ρ : HilbertRepresentation.{v,z} H}
  {ι : Type i} [Fintype ι] {δ : ι → HilbertRepresentation.{v,r} H}
  {κ : Type k} [Fintype κ] {τ : κ → HilbertRepresentation.{v,l} G}

/-- Translate the orthogonal sum by one representative of each left coset of `U`. -/
theorem IsOrthogonalSumOf.translatedSubfamily (hs : ρ.IsOrthogonalSumOf δ) (hu : π.IsUnitary)
    (J : ρ.Space →ₗᵢ[ℂ] π.Space) (hJ : ∀ (h : H) z, J (ρ.action h z) = π.action h (J z))
    (ho : π.HasOrthogonalTranslates U J) :
    (π.restrict H).HasOrthogonalSubfamily (fun a : (G ⧸ U) × ι => (δ a.2).conjNormal a.1.out⁻¹) := by
  obtain ⟨b,hb,horth,_⟩ := hs
  let L (g : G) : π.Space →ₗᵢ[ℂ] π.Space :=
    { toLinearMap := (π.action g).toLinearMap
      norm_map' := fun x => by
        change ‖π.action g x‖ = ‖x‖
        rw [← Real.sqrt_sq (norm_nonneg (π.action g x)), ← Real.sqrt_sq (norm_nonneg x),
          ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),hu] }
  refine ⟨fun a => (L a.1.out).comp (J.comp (b a.2)),fun a =>
    ⟨(δ a.2).isIrreducible_conjNormal _ (hb a.2).1,?_⟩,?_⟩
  · intro h x
    let g := a.1.out
    change π.action g (J (b a.2 ((δ a.2).action (MulAut.conjNormal g⁻¹ h) x))) =
      π.action h (π.action g (J (b a.2 x)))
    rw [(hb a.2).2, hJ]
    change (π.action g * π.action (g⁻¹ * (h : G) * (g⁻¹)⁻¹)) _ = (π.action h * π.action g) _
    rw [← map_mul, ← map_mul, inv_inv, ← mul_assoc, mul_inv_cancel_left]
  · rintro ⟨q,a⟩ ⟨p,c⟩ h x y
    change ⟪π.action q.out (J (b a x)),π.action p.out (J (b c y))⟫_ℂ = 0
    by_cases he : q = p
    · subst p
      rw [hu, J.inner_map_map]
      exact horth a c (fun e => h (e ▸ rfl)) x y
    have hn : q.out⁻¹ * p.out ∉ U := by
      intro h'
      exact he ((QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.mpr h').trans
        (QuotientGroup.out_eq' p)))
    rw [← hu q.out⁻¹, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      ← mul_apply_eq_comp, ← map_mul]
    exact ho _ hn _ _

/-- Counting all translates replaces `[G:H]` by `[U:H]` in the index bound. -/
theorem IsOrthogonalSumOf.card_le_mul_relIndex_of_orthogonalTranslates [Finite (G ⧸ H)]
    (ht : π.IsOrthogonalSumOf τ) (hu : π.IsUnitary) (hs : ρ.IsOrthogonalSumOf δ)
    (J : ρ.Space →ₗᵢ[ℂ] π.Space) (hJ : ∀ (h : H) z, J (ρ.action h z) = π.action h (J z))
    (hU : H ≤ U) (ho : π.HasOrthogonalTranslates U J) :
    Fintype.card ι ≤ Fintype.card κ * H.relIndex U := by
  let : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : U.FiniteIndex := Subgroup.finiteIndex_of_le hU
  let := Fintype.ofFinite (G ⧸ H)
  let := Fintype.ofFinite (G ⧸ U)
  have h := ht.card_subfamily_le_mul_index hu (hs.translatedSubfamily hu J hJ ho)
  have hq : Fintype.card (G ⧸ U) = U.index := by rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  rw [Fintype.card_prod,hq,mul_comm U.index, ← Subgroup.relIndex_mul_index hU, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (hq ▸ Fintype.card_pos)
end HilbertRepresentation

namespace ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private unitary_of_zeroLevi_discreteSeries from Langlands.Representation.RealReductive.ComponentInductionSum
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n m : ℕ}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
local notation "H" => Subgroup.connectedComponentOfOne G

/-- A normal subgroup containing the identity component and the compact
parameter stabilizers, with a bound on its number of components. -/
def HasStabilizerCount (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (d t : ℕ) : Prop :=
  ∃ U : Subgroup G, U.Normal ∧ H ≤ U ∧ P.HasComponentStabilizerBound σ U ∧
    (d - 1) * (H).relIndex U < t

theorem HasGeneratingCorootFamily.le_mul_relIndex (hf : P.HasGeneratingCorootFamily σ (n+1))
    (hI : R.IsInnerType) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hm : P.HasFineInductionSum σ 0 m) {U : Subgroup G} [U.Normal]
    (hU : H ≤ U) (hs : P.HasComponentStabilizerBound σ U) : 2 ^ (n+1) ≤ m * (H).relIndex U := by
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨τ,ht,hdτ,F,⟨hQ,hv,hx⟩,_⟩ := hf
  obtain ⟨_,_,⟨_,_,_,_,hδ,_⟩,_⟩ := CorootFamily.hasLimitSumAt.{u,v,w,w} F P.componentPair hQ τ hdτ hv hx
  obtain ⟨J,hJ,ho⟩ := ht.exists_orthogonalTranslates 0 hI hd.1 (unitary_of_zeroLevi_discreteSeries P σ hd) hU hs
  obtain ⟨_,_,_,hu,ht',_⟩ := hm
  simpa using ht'.card_le_mul_relIndex_of_orthogonalTranslates hu hδ J hJ hU ho

theorem HasGeneratingCorootFamily.le_of_stabilizerCount (hf : P.HasGeneratingCorootFamily σ (n+1))
    (hI : R.IsInnerType) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hm : P.HasFineInductionSum σ 0 m) {d : ℕ} (hc : P.HasStabilizerCount σ d (2 ^ (n+1))) : d ≤ m := by
  obtain ⟨U,hN,hU,hs,h⟩ := hc
  by_contra! hlt
  exact h.not_ge ((hf.le_mul_relIndex hI hd hm hU hs).trans
    (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hlt)))

/-- The stabilizer count is sufficient to lift the relative family sum. -/
theorem RelativeCorootFamily.hasCayleyDecomposition_of_stabilizerCount
    {S : ParabolicPair R} (F : S.RelativeCorootFamily (n+1))
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity ρ)
    (hx : S.zeroLevi.HasSeriesVector ρ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hf : ∀ i g, ¬ F.IsSingleFlip i g)
    (hb : P.leviSubgroup = ⊤ ∨ (P.zeroLeviParabolic S hp.1).HasStabilizerCount
      (P.zeroLeviParabolicCoefficient S hp.1 ρ)
      (Module.finrank ℂ (S.normalizedInduction ρ ν).commutant) (2 ^ (n+1))) :
    S.HasCayleyDecomposition ρ ν := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  have hs : S.IsBasicData ρ ν := ⟨F.isCuspidal,.inl hd⟩
  obtain ⟨Y,hY,ho⟩ := S.exists_lexRegular (Submodule.inclusion hp.1 P.regularElement)
  let T := S.withRegular Y hY
  have hclosed : ∀ γ ∈ T.positiveRoots, 0 ≤ γ (Submodule.inclusion hp.1 P.regularElement) := by
    intro γ hg
    exact ((ho γ hg.1).mp hg.2).elim LT.lt.le (fun h => h.1.ge)
  have hg : (P.zeroLeviParabolic T hp.1).HasGeneratingCorootFamily
      (P.zeroLeviParabolicCoefficient T hp.1 ρ) (n+1) := F.hasGeneratingCorootFamily ρ P hp hd hv hx hf
  have hd' := P.zeroLeviParabolicCoefficient_discreteSeries T hp.1 ρ hd
  obtain ⟨m,hm,_⟩ := (P.zeroLeviParabolic T hp.1).exists_fineInductionSum_of_generatingCorootFamily
    (P.zeroLeviParabolicCoefficient T hp.1 ρ) hJ hd' hg
  have hinner : (P.zeroLeviParabolic T hp.1).HasFineInductionSum (P.zeroLeviParabolicCoefficient T hp.1 ρ)
      (P.zeroLeviParabolicInnerParameter T hp.1 ν) m := by
    rw [show P.zeroLeviParabolicInnerParameter T hp.1 ν = 0 from hp.innerParameter_eq_zero F.C ν hn]
    exact hm
  refine (S.hasCayleyDecomposition_iff_exists_fineInductionSum ρ ν hR).mpr
    ⟨m,S.hasFineInductionSum_of_withRegular ρ ν Y hY hR hs hν
      (P.hasFineInductionSum_of_zeroLeviParabolic T hp.1 ρ ν hI hd.1 hs.isUnitary hν hclosed hinner ?_)⟩
  exact hb.imp_right fun h => (S.finrank_commutant_withRegular ρ ν Y hY hR hs hν).le.trans
    (hg.le_of_stabilizerCount hJ hd' hm h)

end ParabolicPair
end Langlands.RealReductive
