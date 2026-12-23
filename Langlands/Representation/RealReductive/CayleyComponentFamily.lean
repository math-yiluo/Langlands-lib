import Langlands.Representation.RealReductive.CayleyReducingFamily
import Langlands.Representation.RealReductive.ReductiveRealizationFineLimit

/-! # Induction on a connected zero Levi using the component pair -/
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

/-- In a connected ambient group the component pair has the full zero Levi. -/
def componentZeroLeviEquivOfConnected : P.componentPair.zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup where
  toFun := P.componentZeroLeviInclusion
  invFun m := ⟨identityComponentContinuousMulEquiv.symm (m : G),
    (P.componentPair_zeroLevi _).mpr m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := P.continuous_componentZeroLeviInclusion
  continuous_invFun := (identityComponentContinuousMulEquiv.symm.continuous.comp
    continuous_subtype_val).subtype_mk _

theorem componentCoefficient_discreteSeries_of_connected
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    P.componentPair.zeroLevi.IsIrreducibleDiscreteSeries (P.componentCoefficient σ) := by
  have he : P.zeroLevi.dagger = P.componentPair.zeroLevi.dagger := by
    rw [P.zeroLevi_dagger, P.componentPair.zeroLevi_dagger]; rfl
  exact P.zeroLevi.isIrreducibleDiscreteSeries_toUnitsEquiv P.componentPair.zeroLevi
    P.componentZeroLeviEquivOfConnected.symm (fun _ => rfl) he hd

/-- Keep the precise cardinality of the limit sum from the component pair. -/
theorem hasFineInductionSum_of_componentFamily (hR : R.IsConnectedRealPoints)
    (ht : R.HasCompactCartan) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hf : P.componentPair.HasReducingFamily (P.componentCoefficient σ) ν (n+1)) :
    P.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  let H := Subgroup.connectedComponentOfOne G
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let e : H ≃ₜ* G := identityComponentContinuousMulEquiv
  obtain ⟨t,p,⟨_,hr,_,δ,hδ,hl⟩,-⟩ := HasReducingFamily.hasLimitSumAt.{u,v,w,w} hf
    hR.identityComponent (P.componentCoefficient_discreteSeries_of_connected σ hd)
  let τ (i : Fin (2 ^ (n+1))) := (δ i).comapEquiv e.symm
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

variable (P S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- Use a reducing family in the identity component of a connected zero Levi.
The commutant is tested on the given ambient induction. -/
theorem hasFineInductionSum_of_zeroLeviComponentFamily [ConnectedSpace P.zeroLeviSubgroup]
    (hR : R.IsConnectedRealPoints) (hc : S.IsCuspidal) (hp : P.IsCuspidal)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hf : (P.zeroLeviParabolic S hle).componentPair.HasReducingFamily
      ((P.zeroLeviParabolic S hle).componentCoefficient (P.zeroLeviParabolicCoefficient S hle σ))
      (P.zeroLeviParabolicInnerParameter S hle ν) (n+1))
    (hb : P.leviSubgroup = ⊤ ∨ Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  have hM := P.zeroLevi_isConnectedRealPoints_of_connectedSpace hR
  have hs : S.IsBasicData σ ν := ⟨hc,.inl hd⟩
  let X := Submodule.inclusion hle P.regularElement
  obtain ⟨H,hH,ho⟩ := S.exists_lexRegular X
  let T := S.withRegular H hH
  have hclosed : ∀ γ ∈ T.positiveRoots, 0 ≤ γ X := by
    intro γ hg
    exact ((ho γ hg.1).mp hg.2).elim LT.lt.le (fun h => h.1.ge)
  have hi := (P.zeroLeviParabolic T hle).hasFineInductionSum_of_componentFamily
    (P.zeroLeviParabolicCoefficient T hle σ) (P.zeroLeviParabolicInnerParameter T hle ν) hM
    (P.zeroLevi_hasCompactCartan_of_isCuspidal hp)
    (P.zeroLeviParabolicCoefficient_discreteSeries T hle σ hd)
    (fun g => hs.isUnitary (P.zeroLeviParabolicCoefficientEquiv T hle g))
    (fun Z => hν ⟨_, Z.prop.1⟩) hf
  refine S.hasFineInductionSum_of_withRegular σ ν H hH hR hs hν
    (P.hasFineInductionSum_of_zeroLeviParabolic T hle σ ν (connectedRealPointsInnerType _ _ R hR)
      hd.1 hs.isUnitary hν hclosed hi ?_)
  exact hb.imp_right fun h => (S.finrank_commutant_withRegular σ ν H hH hR hs hν).le.trans h

end Langlands.RealReductive.ParabolicPair
