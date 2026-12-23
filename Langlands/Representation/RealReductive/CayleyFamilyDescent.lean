import Langlands.Representation.RealReductive.CayleyFamilyCentralizer
import Langlands.Representation.RealReductive.CayleySeriesSummand

/-! # Iterated Cayley descent for an ordered family of coroots -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.CorootFamily
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 3500000

/-- Conditions on an ordered family and the original inducing data for a
sequence of rank-one descents through connected groups. -/
def IsAdapted (F : R.CorootFamily n) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) : Prop :=
  ∃ hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype,
    F.HasConnectedCentralizers ∧ F.InChamberOrder P hP ∧ F.HasParity P σ ∧
    P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)

variable {F : R.CorootFamily (n+1)} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}

/-- The rank-one steps can be iterated without specifying any of the
intermediate discrete-series representations or their parameters. -/
theorem IsAdapted.hasCayleyDescent (h : F.IsAdapted P σ) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) :
    P.HasCayleyDescent σ ((F.X : R.lieAlgebra) : A) (n+1) := by
  induction n generalizing G with
  | zero =>
    obtain ⟨hP,hc,-,hv,hs⟩ := h
    have := F.connectedSpace hc
    exact F.hasCayleyDescent_one P hP σ hR hd hv hs
  | succ n ih =>
    obtain ⟨hP,hc,ho,hv,hs⟩ := h
    have := F.connectedSpace hc
    obtain ⟨Q,D,⟨hreg,hsp,hsg,hpar,hk⟩,-⟩ :=
      RealCartanRootTriple.exists_corootChart_of_stronglyOrthogonal F.hh F.hd F.α F.C F.hr F.ho
    have hle : Q.splitPart ≤ P.splitPart := by
      rw [hsp]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((F.C 0).corootInSplitPart P hP).property
    obtain ⟨τ,hτ,hdτ,huτ,hsτ⟩ := Q.exists_componentConstituent_hasSeriesVector P hle σ hd hu hs
    have hM := F.connectedSpace_zeroLevi Q hsp hc
    have hT : (F.tail P hP Q hle hsp).IsAdapted (Q.zeroLeviParabolic P hle).componentPair τ := by
      refine ⟨F.tail_splitPart P hP Q hle hsp,F.tail_hasConnectedCentralizers Q hsp P hP hle hc,
        F.tail_inChamberOrder P hP Q hle hsp ho,F.tail_hasParity P σ hP Q hle hsp hd.1 hu hv τ hτ,?_⟩
      rw [F.tail_X P hP Q hle hsp]
      exact hsτ
    have hinner := ih hT (Q.zeroLevi_isConnectedRealPoints_of_connectedSpace hR).identityComponent hdτ huτ
    rw [F.tail_X P hP Q hle hsp] at hinner
    refine ParabolicPair.HasCayleyDescent.step hR Q D P hle σ hd ?_ ?_ τ hτ ?_ hinner
    · rw [show Submodule.inclusion hle Q.regularElement = (F.C 0).corootInSplitPart P hP from
        Subtype.ext hreg]
      exact F.head_closed P hP ho
    · obtain ⟨c,he,hc⟩ := hv 0
      rw [show D.inducingSign P hle = c from Subtype.ext (hsg.trans he.symm), hpar]
      exact hc
    · let Y : D.h := ⟨F.X,hk F.X F.hx⟩
      obtain ⟨Z,hZ⟩ := Q.exists_zeroLeviCartanInclusion_eq RealReductive.zeroLeviLieAlgebra D.hh D.hQ Y F.hx
      refine ⟨Z,?_⟩
      rw [← Q.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra]
      exact congrArg (fun W : D.h => ((W : R.lieAlgebra) : A)) hZ

/-- The common parameter of the signed chain has the prescribed vector. -/
theorem IsAdapted.hasSignedCayleyChain (h : F.IsAdapted P σ) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (p : t →ₗ[ℝ] ℂ), P.HasSignedCayleyChain σ 0 t p (n+1) ∧
      ((R.corootVector t p : R.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) :=
  (h.hasCayleyDescent hR hd hu).hasSignedCayleyChain
    (hasAbelianCompactCentralizer_of_real_roots F.hh F.α F.hr F.ho F.X F.hcov)

/-- Each of the coroots contributes a factor of two to the limit sum. -/
theorem IsAdapted.hasLimitSumAt (h : F.IsAdapted P σ) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (p : t →ₗ[ℝ] ℂ),
      R.HasLimitSumAt.{u,v,k,max v w} t p (P.normalizedInduction σ 0) (2 ^ (n+1)) ∧
      ((R.corootVector t p : R.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) := by
  obtain ⟨t,p,hs,hp⟩ := h.hasSignedCayleyChain hR hd hu
  exact ⟨t,p,hs.hasLimitSumAt,hp⟩

theorem IsAdapted.hasFineInductionSum (h : F.IsAdapted P σ) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) :
    P.HasFineInductionSum σ 0 (2 ^ (n+1)) := by
  obtain ⟨_,_,hs,-⟩ := h.hasSignedCayleyChain hR hd hu
  exact hs.hasFineInductionSum

theorem IsAdapted.hasCayleyDecomposition (h : F.IsAdapted P σ) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) :
    P.HasCayleyDecomposition σ 0 := by
  obtain ⟨_,_,hs,-⟩ := h.hasSignedCayleyChain hR hd hu
  exact hs.hasCayleyDecomposition

end Langlands.RealReductive.RealReductiveGroup.CorootFamily
