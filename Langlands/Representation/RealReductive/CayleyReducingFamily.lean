import Langlands.Representation.RealReductive.CayleyFamilyDescent
import Langlands.Representation.RealReductive.CayleyChamberEquivalence
import Langlands.Representation.RealReductive.CayleyNormOneReduction

/-! # Coroot families for arbitrary chambers and imaginary outer exponents -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.connectedComponentNormal
universe u v w k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 3200000

/-- A full family on the inducing Cartan at zero exponent with the parity,
connected centralizer and parameter tests, independent of the chamber. -/
def HasReducingFamily (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (m : ℕ) : Prop :=
  ν = 0 ∧ ∃ F : R.CorootFamily m,
    P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype ∧
    F.HasConnectedCentralizers ∧ F.HasParity P σ ∧
    P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)

namespace HasReducingFamily
variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

theorem connectedSpace (h : P.HasReducingFamily σ ν (n+1)) : ConnectedSpace G := by
  obtain ⟨-,F,-,hc,-⟩ := h
  exact F.connectedSpace hc

theorem isCuspidal (h : P.HasReducingFamily σ ν n) : P.IsCuspidal := by
  obtain ⟨-,F,hP,-⟩ := h
  exact P.isCuspidal_of_hasCompactCartan ⟨_,P.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra F.hh hP⟩

/-- A choice of chamber orders the successive coroots. The Hilbert
isometry back to the original chamber preserves the common limit data. -/
theorem hasLimitSumAt (h : P.HasReducingFamily σ ν (n+1)) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (p : t →ₗ[ℝ] ℂ),
      R.HasLimitSumAt.{u,v,k,max v w} t p (P.normalizedInduction σ ν) (2 ^ (n+1)) ∧
      P.zeroLevi.HasSeriesVector σ ((R.corootVector t p : R.lieAlgebra) : A) := by
  have hb : P.IsBasicData σ ν := ⟨h.isCuspidal,.inl hd⟩
  obtain ⟨rfl,F,hP,hc,hv,hs⟩ := h
  obtain ⟨H,hH,ho⟩ := P.exists_orderedRegular (fun i => (F.C i).corootInSplitPart P hP)
  have ha : F.IsAdapted (P.withRegular H hH) σ :=
    ⟨hP,hc,fun γ hg => ho γ hg.1 hg.2,hv,hs⟩
  obtain ⟨t,p,⟨ht,hr,_,δ,hδ,hl⟩,he⟩ :=
    RealReductiveGroup.CorootFamily.IsAdapted.hasLimitSumAt.{u,v,w,k} ha hR hd hb.isUnitary
  obtain ⟨e,heq⟩ := P.exists_isometryEquiv_withRegular σ 0 H hH hR hb (fun _ => rfl)
  have hu := P.isUnitary_normalizedInduction σ 0 (connectedRealPointsInnerType _ _ R hR)
    hb.isUnitary (fun _ => rfl)
  exact ⟨t,p,⟨ht,hr,hu,δ,hδ.of_ambientIsometry e heq,hl⟩,he.symm ▸ hs⟩

theorem hasFineInductionSum (h : P.HasReducingFamily σ ν (n+1)) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) : P.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  have := h.connectedSpace
  obtain ⟨_,_,hs,-⟩ := hasLimitSumAt.{u,v,w,w} h hR hd
  exact hs.hasFineInductionSum

theorem hasCayleyDecomposition (h : P.HasReducingFamily σ ν (n+1)) (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) : P.HasCayleyDecomposition σ ν :=
  (P.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr ⟨_,h.hasFineInductionSum hR hd⟩
end HasReducingFamily

variable (P S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)

/-- A reducing family in a zero Levi gives a decomposition in the ambient
group when the commutant dimension is small enough or the Levi is full.
Only the restriction of the imaginary exponent to the inner pair vanishes. -/
theorem hasFineInductionSum_of_zeroLeviFamily (hR : R.IsConnectedRealPoints) (hc : S.IsCuspidal)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hf : (P.zeroLeviParabolic S hle).HasReducingFamily (P.zeroLeviParabolicCoefficient S hle σ)
      (P.zeroLeviParabolicInnerParameter S hle ν) (n+1))
    (hb : P.leviSubgroup = ⊤ ∨ Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasFineInductionSum σ ν (2 ^ (n+1)) := by
  have := hf.connectedSpace
  have hM := P.zeroLevi_isConnectedRealPoints_of_connectedSpace hR
  have hs : S.IsBasicData σ ν := ⟨hc,.inl hd⟩
  let X := Submodule.inclusion hle P.regularElement
  obtain ⟨H,hH,ho⟩ := S.exists_lexRegular X
  let T := S.withRegular H hH
  have hclosed : ∀ γ ∈ T.positiveRoots, 0 ≤ γ X := by
    intro γ hg
    exact ((ho γ hg.1).mp hg.2).elim LT.lt.le (fun h => h.1.ge)
  have ht : (P.zeroLeviParabolic T hle).HasReducingFamily (P.zeroLeviParabolicCoefficient T hle σ)
      (P.zeroLeviParabolicInnerParameter T hle ν) (n+1) := hf
  have hi := ht.hasFineInductionSum hM (P.zeroLeviParabolicCoefficient_discreteSeries T hle σ hd)
  refine S.hasFineInductionSum_of_withRegular σ ν H hH hR hs hν
    (P.hasFineInductionSum_of_zeroLeviParabolic T hle σ ν (connectedRealPointsInnerType _ _ R hR)
      hd.1 hs.isUnitary hν hclosed hi ?_)
  exact hb.imp_right fun h => (S.finrank_commutant_withRegular σ ν H hH hR hs hν).le.trans h

theorem hasCayleyDecomposition_of_zeroLeviFamily (hR : R.IsConnectedRealPoints) (hc : S.IsCuspidal)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hf : (P.zeroLeviParabolic S hle).HasReducingFamily (P.zeroLeviParabolicCoefficient S hle σ)
      (P.zeroLeviParabolicInnerParameter S hle ν) (n+1))
    (hb : P.leviSubgroup = ⊤ ∨ Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2 ^ (n+1)) :
    S.HasCayleyDecomposition σ ν :=
  (S.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
    ⟨_,P.hasFineInductionSum_of_zeroLeviFamily S hle σ ν hR hc hd hν hf hb⟩

end Langlands.RealReductive.ParabolicPair
