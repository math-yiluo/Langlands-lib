import Langlands.Representation.RealReductive.CayleyCommonParameter

/-! # Iterating signed Cayley induction through connected Levi subgroups -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
set_option maxHeartbeats 3500000

/-- Successive signed extensions of the inducing coefficient, ending with
a signed Levi limit at the last wall. Each group in the chain is connected
and satisfies the full real points hypothesis. -/
inductive HasSignedCayleyChain : {G : Type v} → [Group G] → [TopologicalSpace G] →
    [IsTopologicalGroup G] → {R : RealReductiveGroup A G} → (P : ParabolicPair R) →
    HilbertRepresentation.{v,w} P.zeroLeviSubgroup → P.ComplexDual →
    (t : LieSubalgebra ℝ R.lieAlgebra) → (t →ₗ[ℝ] ℂ) → ℕ → Prop where
  | single {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : RealReductiveGroup A G} [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
      {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
      (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
      (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
      (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
      [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
      (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup)
      (S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)) (lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)
      (hw : R.IsCompactRegularWall S (C.inverseCayleyRoot hh.1) lam)
      (hs : C.IsWallLeviLimit hh ht Q hQ S lam σ) :
      HasSignedCayleyChain Q σ 0 (C.inverseCayleyCartan hh.1) lam 1
  | step {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : RealReductiveGroup A G} [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
      {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
      (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
      (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
      (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
      (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
      (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
      (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
      (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
      (hclosed : ∀ ξ ∈ P.positiveRoots, 0 ≤ ξ (Submodule.inclusion hle Q.regularElement))
      (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
      (S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)) (lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)
      (hw : R.IsCompactRegularWall S (C.inverseCayleyRoot hh.1) lam)
      (hm : (Q.zeroLeviParabolic P hle).IsComponentExtensionInduction
        (Q.zeroLeviParabolicCoefficient P hle σ) τ (C.connectedComponent_le_wallLeviExtension hh ht Q hQ)
        (C.innerWallSign hh ht Q hQ (Q.zeroLeviParabolic P hle))
        (C.wallLeviExtensionSign hh ht Q hQ).property (wallResidualSign S (C.inverseCayleyRoot hh.1) lam))
      {n : ℕ} (hs : HasSignedCayleyChain (Q.zeroLeviParabolic P hle).componentPair τ
        (Q.zeroLeviParabolicInnerParameter P hle ν)
        (Q.zeroLevi.identityComponentCartanSubalgebra (Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h))
        (C.wallLeviConnectedParameter hh Q hQ lam) n) :
      HasSignedCayleyChain P σ ν (C.inverseCayleyCartan hh.1) lam (n + 1)

namespace HasSignedCayleyChain
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {n : ℕ}

/-- Every step doubles the number of irreducible limits at the common
parameter, in any chosen Hilbert universe. -/
theorem hasLimitSumAt (hc : P.HasSignedCayleyChain σ ν t lam n) :
    R.HasLimitSumAt.{u,v,i,max v w} t lam (P.normalizedInduction σ ν) (2 ^ n) := by
  induction hc with
  | single hR C hh hα ht Q hQ σ S lam hw hs =>
    rw [pow_one]
    exact C.hasLimitSumAt_of_wallLeviLimit hh ht Q hQ hα hR hw hs
  | step hR C hh hα ht Q hQ P hle σ ν τ hu hν hclosed hz S lam hw hm hs ih =>
    rw [pow_succ']
    exact C.hasLimitSumAt_of_innerInduction hh ht Q hQ P hle σ ν τ hα hR hu hν hclosed hz hw hm ih

theorem connected (hc : P.HasSignedCayleyChain σ ν t lam n) :
    ConnectedSpace G ∧ R.IsConnectedRealPoints := by
  cases hc with
  | single hR => exact ⟨inferInstance,hR⟩
  | step hR => exact ⟨inferInstance,hR⟩

theorem hasFineInductionSum (hc : P.HasSignedCayleyChain σ ν t lam n) :
    P.HasFineInductionSum σ ν (2 ^ n) := by
  let := hc.connected.1
  exact (hasLimitSumAt.{u,v,w,w} hc).hasFineInductionSum

theorem hasCayleyDecomposition (hc : P.HasSignedCayleyChain σ ν t lam n) :
    P.HasCayleyDecomposition σ ν :=
  (P.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hc.connected.2).mpr
    ⟨_,hc.hasFineInductionSum⟩

end HasSignedCayleyChain
end Langlands.RealReductive.ParabolicPair
