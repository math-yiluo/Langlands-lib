import Langlands.Representation.RealReductive.CayleyConnectedFamily
import Langlands.Representation.RealReductive.CayleySeriesCartan

/-! # Imaginary induction through a connected intermediate zero Levi -/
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
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 2400000
section Connected
variable [ConnectedSpace G] (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- Return a common-parameter limit sum on the component pair to the
connected group, preserving the exact length. -/
theorem hasFineInductionSum_of_componentLimitSum (ht : R.HasCompactCartan)
    (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    {t : LieSubalgebra ℝ R.identityComponent.lieAlgebra} {p : t →ₗ[ℝ] ℂ}
    (hs : R.identityComponent.HasLimitSumAt.{u,v,w,max v w} t p
      (P.componentPair.normalizedInduction (P.componentCoefficient σ) ν) n) :
    P.HasFineInductionSum σ ν n := by
  let H := Subgroup.connectedComponentOfOne G
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let e : H ≃ₜ* G := identityComponentContinuousMulEquiv
  obtain ⟨_,hr,_,δ,hδ,hl⟩ := hs
  let τ (i : Fin n) := (δ i).comapEquiv e.symm
  have hlim (i) : R.IsFineLimit (τ i) ∧ (τ i).IsUnitary := by
    obtain ⟨Δ,hΔ⟩ := (hl i).2
    obtain ⟨_,hj,_,_⟩ := hδ
    have hfi := hr.isFineLimit hΔ (hj i).1
    exact ⟨R.identityComponent.isFineLimit_toUnitsEquiv R e (fun _ => rfl) rfl hfi,
      fun g => (hl i).1 (e.symm g)⟩
  have hI := R.isInnerType_of_connectedSpace
  refine P.hasFineInductionSum_of_fineLimits σ ν hI ht
    (P.isUnitary_normalizedInduction σ ν hI hu hν) τ ?_ hlim
  have hsum := hδ.of_ambientIsometry (δ' := (P.normalizedInduction σ ν).restrict H)
    (P.componentInductionEquiv σ ν hI hu).symm (by
      intro g x
      apply (P.componentInductionEquiv σ ν hI hu).injective
      let f := P.componentInductionEquiv σ ν hI hu
      let ρ := P.componentPair.normalizedInduction (P.componentCoefficient σ) ν
      exact (f.apply_symm_apply (ρ.action g x)).trans
        ((P.componentInductionEquiv_intertwines σ ν hI hu g (f.symm x)).trans
          (congrArg (ρ.action g) (f.apply_symm_apply x))).symm)
  obtain ⟨j,hj,ho,hs⟩ := hsum
  exact ⟨j, fun i => ⟨(hlim i).1.1.1, fun g => (hj i).2 (e.symm g)⟩, ho, hs⟩
end Connected

namespace RelativeCorootFamily
variable {S : ParabolicPair R} (F : S.RelativeCorootFamily (n+1))
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
  (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)

include hp in
/-- Only the zero Levi of the chosen coarsening needs to be connected. -/
theorem hasFineInductionSum_of_connectedZeroLevi [ConnectedSpace P.zeroLeviSubgroup]
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity σ)
    (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hb : P.leviSubgroup = ⊤ ∨ Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  have hs : S.IsBasicData σ ν := ⟨F.isCuspidal,.inl hd⟩
  have hc := (hp.cuspidal_and_finrank F.C F.hh F.hr F.ho).1
  have hle := hp.1
  let X := Submodule.inclusion hle P.regularElement
  obtain ⟨H,hH,ho⟩ := S.exists_lexRegular X
  let T := S.withRegular H hH
  have hclosed : ∀ γ ∈ T.positiveRoots, 0 ≤ γ X := by
    intro γ hg
    exact ((ho γ hg.1).mp hg.2).elim LT.lt.le (fun h => h.1.ge)
  let B := P.zeroLeviParabolic T hle
  let ρ := P.zeroLeviParabolicCoefficient T hle σ
  let ξ := P.zeroLeviParabolicInnerParameter T hle ν
  let : ConnectedSpace (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hd' := B.componentCoefficient_discreteSeries_of_connected ρ
    (P.zeroLeviParabolicCoefficient_discreteSeries T hle σ hd)
  obtain ⟨t,p,hl,-⟩ := CorootFamily.hasLimitSumAt.{u,v,w,w} (F.innerFamily P hp) B.componentPair
    (F.innerFamily_splitPart P hp) (B.componentCoefficient ρ) hd'
    (F.innerFamily_hasParity σ P hp hv) (F.innerFamily_hasSeriesVector σ P hp hx)
  have hi : B.HasFineInductionSum ρ ξ (2 ^ (n+1)) := by
    rw [show ξ = 0 from hp.innerParameter_eq_zero F.C ν hn]
    exact B.hasFineInductionSum_of_componentLimitSum ρ 0 (P.zeroLevi_hasCompactCartan_of_isCuspidal hc)
      (fun g => hs.isUnitary (P.zeroLeviParabolicCoefficientEquiv T hle g)) (fun _ => rfl) hl
  refine S.hasFineInductionSum_of_withRegular σ ν H hH hR hs hν
    (P.hasFineInductionSum_of_zeroLeviParabolic T hle σ ν (connectedRealPointsInnerType _ _ R hR)
      hd.1 hs.isUnitary hν hclosed hi ?_)
  exact hb.imp_right fun h => (S.finrank_commutant_withRegular σ ν H hH hR hs hν).le.trans h

/-- Connectedness and the dimension test for lifting through the common split kernel. -/
def HasConnectedKernelBound : Prop :=
  ConnectedSpace (F.prefixCentralizer 0) ∧
    (F.prefixCentralizer 0 = Set.univ ∨
      Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1))

/-- The common split kernel has connected centralizer. Later centralizers may be disconnected. -/
theorem hasFineInductionSum_of_connectedKernel (hR : R.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hv : F.HasRelativeParity σ) (hx : S.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0) (h : F.HasConnectedKernelBound σ ν) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  obtain ⟨hc,hb⟩ := h
  obtain ⟨Q,hQ⟩ := S.exists_corootCoarsening F.hS F.α F.C
  rw [F.prefixCentralizer_zero Q hQ] at hc
  have hs : Function.Surjective Q.zeroLeviPart := fun z =>
    ⟨⟨z,Q.zeroLeviSubgroup_le_leviSubgroup z.property⟩,Q.zeroLeviPart_of_mem z⟩
  have : ConnectedSpace Q.zeroLeviSubgroup := hs.connectedSpace Q.continuous_zeroLeviPart
  apply F.hasFineInductionSum_of_connectedZeroLevi σ ν Q hQ hR hd hν hv hx hn
  refine hb.imp_left fun h => ?_
  rw [F.prefixCentralizer_zero Q hQ] at h
  exact SetLike.coe_injective h

end RelativeCorootFamily

namespace SeriesCartan
variable {S : ParabolicPair R} {σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup}
  (T : S.SeriesCartan σ)
variable (α : Fin (n+1) → T.h →ₗ[ℝ] ℂ) (C : ∀ i, R.RealCartanRootTriple T.h (α i))
  (hr : ∀ i, R.IsRealCartanRoot T.h (α i))
  (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots T.h (α i) (α j))
  (hneg : ∀ i, ∀ γ ∈ (C i).negativeCorootRoots, S.VanishesOnSplitKernel α γ → γ T.X ≠ 0)
  (ν : S.ComplexDual)
local notation "F" => T.relativeFamily α C hr ho hneg

/-- The connected-kernel criterion on the Cartan of a discrete series. -/
theorem hasFineInductionSum_of_connectedKernel (hR : R.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hv : ∀ i, ∃ z : σ.Space, z ≠ 0 ∧ σ.action (S.realCorootSign T.hS (C i)) z =
      (F).relativeParitySign i • z)
    (hn : ∀ i, ν ((C i).corootInSplitPart S T.hS) = 0) (hc : ConnectedSpace ((F).prefixCentralizer 0))
    (hb : (F).prefixCentralizer 0 = Set.univ ∨
      Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) :=
  (F).hasFineInductionSum_of_connectedKernel σ ν hR hd hν (fun i => ⟨_,rfl,hv i⟩) T.hs hn ⟨hc,hb⟩

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
