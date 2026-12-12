import Langlands.Representation.RealReductive.CartanExponentialDiscriminant
import Langlands.Representation.RealReductive.CompactElementCentralizer
import Langlands.Representation.RealReductive.CompactLieCentralizer
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.NonEllipticFixedVectorStatement

/-! # Fixed vectors in the absence of elliptic regular elements -/

noncomputable section

open Langlands.LinearLieGroup

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- In the absence of elliptic regular elements, each `k ∈ K⁰` fixes a nonzero vector of `𝔭`. -/
theorem nonEllipticFixedVector : NonEllipticFixedVectorStatement R := by
  intro hNonElliptic k hk
  let K := R.compactToUnits.range
  let H := Langlands.LinearLieGroup.identityComponent K
  have hHK : H ≤ K := identityComponent_le K
  have hHc : IsCompact (H : Set Aˣ) :=
    R.isCompact_compactToUnits_range.of_isClosed_subset
      (isClosed_identityComponent R.isClosed_compactToUnits_range) hHK
  have hkH : R.compactToUnits k ∈ H := by
    let f : R.maximalCompact →* K := R.compactToUnits.rangeRestrict
    have hf : Continuous f := R.isClosedEmbedding_compactToUnits.continuous.subtype_mk _
    have hm := hf.image_connectedComponent_subset (1 : R.maximalCompact)
      (Set.mem_image_of_mem f hk)
    rw [map_one] at hm
    exact ⟨f k, hm, rfl⟩
  obtain ⟨Y, hY, heY⟩ := subset_expUnit_image_of_isCompact
    R.isInvariantPositiveForm_compactToUnits_range hHK hHc (isConnected_identityComponent K) hkH
  have hYK : Y ∈ R.compactLieAlgebra := (mem_lieSubmodule R.isClosed_compactToUnits_range).mpr
    fun s => hHK ((mem_lieSubmodule hHc.isClosed).mp hY s)
  let W := R.compactLieAlgebra ⊓ LinearMap.ker (commutatorMap Y)
  obtain ⟨T, hT⟩ := exists_isMaximalCommutative W
  have hYT : Y ∈ T := hT.maximal Y
    ⟨hYK, LinearMap.mem_ker.mpr (commutatorMap_eq_zero_iff.mpr (Commute.refl Y))⟩
    (fun Z hZ => commutatorMap_eq_zero_iff.mp (LinearMap.mem_ker.mp (hT.le hZ).2))
  have hTmax : IsMaximalCommutative R.compactLieAlgebra T := by
    refine ⟨fun _ hZ => (hT.le hZ).1, hT.commute, ?_⟩
    intro Z hZ hcomm
    exact hT.maximal Z ⟨hZ, LinearMap.mem_ker.mpr
      (commutatorMap_eq_zero_iff.mpr (hcomm Y hYT).symm)⟩ hcomm
  let t := R.compactCommutativeLieSubalgebra hTmax
  let C := (R.lieSubalgebraCentralizer t).toSubmodule ⊓ R.pSpace
  have hC : C ≠ ⊥ := by
    intro hCzero
    have ht := R.isCompactCartan_of_maximalCommutative_of_inf_pSpace_eq_bot hTmax hCzero
    obtain ⟨Z, hZ, hreg, hfix⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan ht.1
    let z : R.maximalCompact := ⟨R.exp Z, R.exp_mem_maximalCompact (ht.2 hZ)⟩
    have hZcompact := R.isCompact_centralizer_of_fixed_pSpace_eq_zero z (fun X hXp hXfix => by
      have hXt : X ∈ t := by
        change X ∈ R.compactCommutativeLieSubalgebra hTmax
        rw [← hfix]
        exact R.mem_fixedSubalgebra.mpr hXfix
      exact Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint _ (ht.2 hXt) hXp)
    exact hNonElliptic ⟨R.exp Z, hreg, hZcompact.inter_right R.isClosed_zeroGroup⟩
  obtain ⟨X, hX, hXzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hYg : Y ∈ R.lieAlgebra := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hYK
    obtain ⟨U, _, rfl⟩ := hYK
    exact U.property
  have hcomm : Commute Y (X : A) :=
    sub_eq_zero.mp (congrArg (fun V : R.lieAlgebra => (V : A))
      (R.mem_lieSubalgebraCentralizer.mp hX.1 ⟨Y, hYg⟩ hYT))
  refine ⟨X, hX.2, hXzero, ?_⟩
  change R.adjoint (k : G) X = X
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  change Commute (R.compactToUnits k : A) (X : A)
  rw [← heY, coe_expUnit]
  exact hcomm.exp_left

end Langlands.RealReductive
