import Langlands.Representation.RealReductive.CayleyCorootChart

/-! # A Cayley descent step on the original Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
set_option maxHeartbeats 3000000

/-- Any member of a full family of strongly orthogonal real roots can serve
as the split root of a rank-one chart, here indexed first. -/
theorem exists_corootChart_of_stronglyOrthogonal {n : ℕ} (hh : R.IsThetaStableCartan h)
    (hd : Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) = n + 1)
    (α : Fin (n+1) → h →ₗ[ℝ] ℂ) (C : ∀ i, R.RealCartanRootTriple h (α i))
    (hr : ∀ i, R.IsRealCartanRoot h (α i))
    (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j)) :
    ∃ (Q : ParabolicPair R) (D : Q.RankOneCayleyChart), (C 0).IsCorootChart D ∧
      ∀ i : Fin n, (C i.succ).compactDirection ∈ D.h := by
  have hc : ∀ ⦃i j⦄, i ≠ j → ⁅(C i).compactDirection, (C j).positive⁆ = 0 := by
    intro i j hij
    obtain ⟨ha,hs,hna,hns⟩ := ho hij
    exact (C i).lie_compactDirection_positive_eq_zero_of_strong_orthogonality
      (C j) (hr i) (hr j) ha hs hna hns
  exact (C 0).exists_corootChart_of_commuting n hh (hr 0) hd
    (fun i => α i.succ) (fun i => C i.succ) (fun i => hr i.succ)
    (fun _ _ hij => hc (Fin.succ_injective _ |>.ne hij)) (fun i => hc i.succ_ne_zero)

/-- The coroot sign belongs to the inducing Levi and acts by the root-count
parity on a nonzero vector. -/
def HasCorootParityVector {β : h →ₗ[ℝ] ℂ} (B : R.RealCartanRootTriple h β)
    (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) : Prop :=
  ∃ c : P.zeroLeviSubgroup, (c : G) = B.corootSign ∧
    ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = B.corootParitySign • z

variable [ConnectedSpace G] {n : ℕ} (hh : R.IsThetaStableCartan h)
  (hd : Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) = n + 1)
  (α : Fin (n+1) → h →ₗ[ℝ] ℂ) (C : ∀ i, R.RealCartanRootTriple h (α i))
  (hr : ∀ i, R.IsRealCartanRoot h (α i))
  (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j))
  (P : ParabolicPair R) (hP : P.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (X : h)

local notation "H" => ((coroot (C 0) : R.lieAlgebra) : A)
local notation "x" => ((X : R.lieAlgebra) : A)

include hh hd hr ho in
/-- The chamber and parity tests can be made on the original inducing data.
The inner descent is only required for discrete-series constituents. -/
theorem hasCayleyDescent_of_coroot (hR : R.IsConnectedRealPoints)
    (hσ : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hX : (X : R.lieAlgebra) ∈ R.realKAlgebra)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ ((C 0).corootInSplitPart P hP))
    (hv : (C 0).HasCorootParityVector P σ)
    (hs : ∀ Q : ParabolicPair R, Q.regular = H → Q.splitPart = Submodule.span ℝ ({H} : Set A) →
      ∀ (hle : Q.splitPart ≤ P.splitPart)
        (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup),
        (Q.zeroLeviParabolic P hle).IsComponentConstituent (Q.zeroLeviParabolicCoefficient P hle σ) τ →
        (Q.zeroLeviParabolic P hle).componentPair.zeroLevi.IsIrreducibleDiscreteSeries τ →
        τ.IsUnitary → (Q.zeroLeviParabolic P hle).componentPair.HasCayleyDescent τ x n) :
    P.HasCayleyDescent σ x (n+1) := by
  obtain ⟨c,hc,he⟩ := hv
  obtain ⟨Q,D,⟨hreg,hsp,hsg,hpar,hk⟩,-⟩ := exists_corootChart_of_stronglyOrthogonal hh hd α C hr ho
  have hle : Q.splitPart ≤ P.splitPart := by
    rw [hsp]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((C 0).corootInSplitPart P hP).property
  obtain ⟨τ,hτ,hdτ,huτ⟩ := (Q.zeroLeviParabolic P hle).exists_discreteSeries_componentConstituent
    (Q.zeroLeviParabolicCoefficient P hle σ) (Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hσ)
  refine ParabolicPair.HasCayleyDescent.step hR Q D P hle σ hσ ?_ ?_ τ hτ ?_
    (hs Q hreg hsp hle τ hτ hdτ huτ)
  · rw [show Submodule.inclusion hle Q.regularElement = (C 0).corootInSplitPart P hP from
      Subtype.ext hreg]
    exact hclosed
  · rw [show D.inducingSign P hle = c from Subtype.ext (hsg.trans hc.symm), hpar]
    exact he
  · let Y : D.h := ⟨X, hk X hX⟩
    obtain ⟨Z,hZ⟩ := Q.exists_zeroLeviCartanInclusion_eq RealReductive.zeroLeviLieAlgebra D.hh D.hQ Y hX
    refine ⟨Z,?_⟩
    rw [← Q.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra]
    exact congrArg (fun W : D.h => ((W : R.lieAlgebra) : A)) hZ

include hh hd hr ho in
/-- When the family accounts for all roots vanishing at the vector, the
same descent step yields the Hilbert decomposition at zero exponent. -/
theorem hasCayleyDecomposition_of_coroot (hR : R.IsConnectedRealPoints)
    (hσ : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hX : (X : R.lieAlgebra) ∈ R.realKAlgebra)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ ((C 0).corootInSplitPart P hP))
    (hv : (C 0).HasCorootParityVector P σ)
    (hs : ∀ Q : ParabolicPair R, Q.regular = H → Q.splitPart = Submodule.span ℝ ({H} : Set A) →
      ∀ (hle : Q.splitPart ≤ P.splitPart)
        (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup),
        (Q.zeroLeviParabolic P hle).IsComponentConstituent (Q.zeroLeviParabolicCoefficient P hle σ) τ →
        (Q.zeroLeviParabolic P hle).componentPair.zeroLevi.IsIrreducibleDiscreteSeries τ →
        τ.IsUnitary → (Q.zeroLeviParabolic P hle).componentPair.HasCayleyDescent τ x n)
    (hcov : ∀ β, R.IsCartanRoot h β → β X = 0 → ∃ i, β = α i ∨ β = -α i) :
    P.HasCayleyDecomposition σ 0 := by
  exact (hasCayleyDescent_of_coroot hh hd α C hr ho P hP σ X hR hσ hX hclosed hv hs).hasCayleyDecomposition
    hh α hr ho X rfl hcov

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
