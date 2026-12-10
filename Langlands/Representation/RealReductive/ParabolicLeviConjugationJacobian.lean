import Langlands.Geometry.Manifold.LinearLieGroup.SubgroupConjugationJacobian
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.ParabolicInducingSlice

/-! # The transverse conjugation determinant for the Levi slice -/

noncomputable section

open Function LinearMap LieAlgebra Set
open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open private mem_zeroGroupLieAlgebra_iff from
  Langlands.Representation.RealReductive.CartanWeylSubgroup

open private leviLieInclusion leviNilradicalDecomposition_apply adjointDifference_decomposition
  charpoly_nilradicalLangLinear_cartan_inv nilradicalLangJacobian_inv from
  Langlands.Representation.RealReductive.ParabolicDiscriminant

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The Levi slice inside the linear realization of the zero group. -/
def leviSliceRange : Subgroup R.zeroGroupToUnits.range :=
  P.leviUnits.comap R.zeroGroupToUnits.range.subtype

@[simp] theorem zeroGroupUnitsEquiv_mem_leviSliceRange (z : R.zeroGroup) :
    R.zeroGroupUnitsEquiv z ∈ P.leviSliceRange ↔ z ∈ P.leviSlice :=
  P.toUnits_mem_leviUnits_iff

/-- The equivalence induced by the linear realization on the Levi slice. -/
def leviSliceRangeEquiv : P.leviSlice ≃ₜ* P.leviSliceRange :=
  QuotientIntegration.subgroupContinuousMulEquiv R.zeroGroupUnitsEquiv _ _
    P.zeroGroupUnitsEquiv_mem_leviSliceRange

/-- The Lie algebra of the Levi slice inside the Lie algebra of the zero group. -/
def leviSliceRangeLie : Submodule ℝ R.zeroGroupLieAlgebra :=
  P.leviGroup.lieAlgebra.toSubmodule.comap R.zeroGroupLieAlgebra.subtype

theorem isExpLieSubgroup_leviSliceRange :
    IsExpLieSubgroup P.leviSliceRange P.leviSliceRangeLie := by
  have hg : P.leviGroup.toUnits.range = P.leviUnits := by
    ext u
    constructor
    · rintro ⟨z, rfl⟩
      exact P.toUnits_mem_leviUnits_iff.mpr z.2
    · intro hu
      obtain ⟨z, rfl⟩ := P.leviUnits_le_range hu
      exact ⟨⟨z, P.toUnits_mem_leviUnits_iff.mp hu⟩, rfl⟩
  have hH : P.leviSliceRange.map R.zeroGroupToUnits.range.subtype =
      R.zeroGroupToUnits.range ⊓ P.leviGroup.toUnits.range := by
    rw [hg]
    ext u
    exact ⟨fun ⟨v, hv, he⟩ => he ▸ ⟨v.2, hv⟩, fun hu => ⟨⟨u, hu.1⟩, hu.2, rfl⟩⟩
  have hC : IsClosed (↑(R.zeroGroupToUnits.range ⊓ P.leviGroup.toUnits.range) : Set 𝔸ˣ) :=
    R.isClosedEmbedding_zeroGroupToUnits.isClosed_range.inter P.leviGroup.isClosed_range
  have hW : P.leviSliceRangeLie.map R.zeroGroupLieAlgebra.subtype = lieSubmodule _ hC := by
    ext X
    rw [mem_lieSubmodule]
    have hL : X ∈ P.leviGroup.lieAlgebra ↔ ∀ t : ℝ,
        expUnit 𝔸 (t • X) ∈ P.leviGroup.toUnits.range :=
      mem_lieSubmodule P.leviGroup.isClosed_range
    refine ⟨fun ⟨Y, hY, he⟩ t => ?_, fun h => ?_⟩
    · have hY₀ := (mem_zeroGroupLieAlgebra_iff R).mp Y.2
      have hY₁ : (Y : 𝔸) ∈ P.leviGroup.lieAlgebra := hY
      rw [← he]
      exact ⟨hY₀ t, (mem_lieSubmodule P.leviGroup.isClosed_range).mp hY₁ t⟩
    · exact ⟨⟨X, (mem_zeroGroupLieAlgebra_iff R).mpr fun t => (h t).1⟩,
        hL.mpr fun t => (h t).2, rfl⟩
  rw [IsExpLieSubgroup, hH, hW]
  exact isExpLieAlgebra_of_isClosed _ hC

private def leviTransverseProjection : R.lieAlgebra →ₗ[ℝ] P.nilradical × P.nilradical :=
  ((LinearMap.fst ℝ P.nilradical (P.leviGroup.lieAlgebra × P.nilradical)).prod
    ((LinearMap.snd ℝ P.leviGroup.lieAlgebra P.nilradical).comp (LinearMap.snd ℝ _ _))).comp
      P.leviNilradicalDecomposition.symm.toLinearMap

private theorem leviTransverseProjection_apply (X : R.lieAlgebra) :
    P.leviTransverseProjection X =
      ((P.leviNilradicalDecomposition.symm X).1, (P.leviNilradicalDecomposition.symm X).2.2) :=
  rfl

private theorem leviTransverseProjection_eq_zero_iff (X : R.lieAlgebra) :
    P.leviTransverseProjection X = 0 ↔ (X : 𝔸) ∈ P.leviGroup.lieAlgebra := by
  constructor
  · intro h
    obtain ⟨⟨U, V, W⟩, rfl⟩ := P.leviNilradicalDecomposition.surjective X
    rw [P.leviTransverseProjection_apply, LinearEquiv.symm_apply_apply] at h
    have hU : U = 0 := congrArg Prod.fst h
    have hW : W = 0 := congrArg Prod.snd h
    rw [hU, hW, leviNilradicalDecomposition_apply P]
    simp only [map_zero, zero_add, add_zero]
    exact V.2
  · intro h
    have he : X = P.leviNilradicalDecomposition (0, ⟨X, h⟩, 0) := by
      rw [leviNilradicalDecomposition_apply P]
      simp only [map_zero, zero_add, add_zero]
      rfl
    rw [he, P.leviTransverseProjection_apply, LinearEquiv.symm_apply_apply]
    rfl

private theorem surjective_leviTransverseProjection_zero (hI : R.IsInnerType) :
    Surjective (P.leviTransverseProjection.comp R.zeroLieAlgebraInclusion) := by
  rintro ⟨U, W⟩
  let X := P.leviNilradicalDecomposition (U, 0, W)
  obtain ⟨Y, hY, hXY⟩ := R.exists_sub_mem_lieZeroGroup hI X
  have hY₀ : P.leviTransverseProjection Y = 0 := by
    apply (P.leviTransverseProjection_eq_zero_iff Y).mpr
    rw [P.mem_leviGroup_lieAlgebra, P.mem_leviLie]
    exact ⟨Y.2, fun H hH => R.commute_of_mem_lieSplitComponent hY ⟨H, P.splitPart_le hH⟩⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R.zeroLieAlgebraInclusion Z = X - Y := by
    rw [← R.range_zeroLieAlgebraInclusion] at hXY
    exact hXY
  refine ⟨Z, ?_⟩
  rw [LinearMap.comp_apply, hZ, map_sub, hY₀, sub_zero, P.leviTransverseProjection_apply,
    show X = P.leviNilradicalDecomposition (U, 0, W) from rfl, LinearEquiv.symm_apply_apply]

private theorem leviTransverseProjection_adjointDifference (z : P.leviSubgroup) (X : R.lieAlgebra) :
    P.leviTransverseProjection (R.adjointDifference (z : G) X) =
      ((P.nilradicalLangLinear z⁻¹).prodMap
        (P.nilradicalLangLinear (P.leviGroup.cartan z)⁻¹)) (P.leviTransverseProjection X) := by
  obtain ⟨⟨U, V, W⟩, rfl⟩ := P.leviNilradicalDecomposition.surjective X
  rw [← adjointDifference_decomposition P z, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]
  simp only [P.leviTransverseProjection_apply, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]

/-- The absolute determinant on the two transverse nilradical factors of the Levi slice. -/
theorem abs_weylDenominator_leviSliceRange (hI : R.IsInnerType) (u : P.leviSliceRange) :
    let z : P.leviSubgroup := ⟨(P.leviSliceRangeEquiv.symm u : R.zeroGroup),
      Subgroup.mem_subgroupOf.mp (P.leviSliceRangeEquiv.symm u).2⟩
    |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator P.leviSliceRangeLie (u : R.zeroGroupToUnits.range)| =
      (P.nilradicalLangJacobian z * Real.exp (P.rho (P.splitCoord z))) ^ 2 := by
  let z : P.leviSubgroup := ⟨(P.leviSliceRangeEquiv.symm u : R.zeroGroup),
    Subgroup.mem_subgroupOf.mp (P.leviSliceRangeEquiv.symm u).2⟩
  let W := P.leviSliceRangeLie
  let h := R.isExpLieAlgebra_zeroGroupUnits
  let T := LinearMap.id - (h.adjoint (u : R.zeroGroupToUnits.range)⁻¹).toLinearMap
  let F := P.leviTransverseProjection.comp R.zeroLieAlgebraInclusion
  have hT : W ≤ W.comap T := fun X hX =>
    W.sub_mem hX (h.adjoint_mem_of_isExpLieSubgroup P.isExpLieSubgroup_leviSliceRange
      (P.leviSliceRange.inv_mem u.2) hX)
  have hker : W = LinearMap.ker F := by
    ext X
    exact (P.leviTransverseProjection_eq_zero_iff (R.zeroLieAlgebraInclusion X)).symm
  let e := (Submodule.quotEquivOfEq W (LinearMap.ker F) hker).trans
    (F.quotKerEquivOfSurjective (P.surjective_leviTransverseProjection_zero hI))
  have he (X : R.zeroGroupLieAlgebra) : e (W.mkQ X) = F X := by
    exact F.quotKerEquivOfSurjective_apply_mk (P.surjective_leviTransverseProjection_zero hI) X
  let D := -((P.nilradicalLangLinear z).prodMap (P.nilradicalLangLinear (P.leviGroup.cartan z)))
  have hconj : e.conj (W.mapQ W T hT) = D := by
    apply LinearMap.ext
    intro q
    obtain ⟨q, rfl⟩ := e.surjective q
    obtain ⟨X, rfl⟩ := W.mkQ_surjective q
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change e (W.mkQ (T X)) = D (e (W.mkQ X))
    rw [he, he]
    have hu : ((u : R.zeroGroupToUnits.range) : 𝔸ˣ) = R.toUnits (z : G) :=
      congrArg (fun t : P.leviSliceRange => ((t : R.zeroGroupToUnits.range) : 𝔸ˣ))
        (P.leviSliceRangeEquiv.apply_symm_apply u).symm
    have hTX : R.zeroLieAlgebraInclusion (T X) =
        -(R.adjointDifference ((z⁻¹ : P.leviSubgroup) : G) (R.zeroLieAlgebraInclusion X)) := by
      apply Subtype.ext
      change (T X : 𝔸) = _
      rw [R.adjointDifference_apply]
      change (X : 𝔸) - (h.adjoint (u : R.zeroGroupToUnits.range)⁻¹ X : 𝔸) =
        -((R.adjoint ((z⁻¹ : P.leviSubgroup) : G) (R.zeroLieAlgebraInclusion X) : 𝔸) - (X : 𝔸))
      rw [R.coe_adjoint_apply]
      simp only [IsExpLieAlgebra.adjoint_val, Subgroup.coe_inv, hu, map_inv, inv_inv]
      abel
    simp only [F, LinearMap.comp_apply, hTX, map_neg, P.leviTransverseProjection_adjointDifference,
      inv_inv, map_inv, D, LinearMap.neg_apply]
  have hd : D.det = (W.mapQ W T hT).det := by
    rw [← hconj]
    change LinearMap.det (e.toLinearMap.comp ((W.mapQ W T hT).comp e.symm.toLinearMap)) = _
    exact LinearMap.det_conj _ e
  change |transverseDet W T| = (P.nilradicalLangJacobian z * Real.exp (P.rho (P.splitCoord z))) ^ 2
  rw [transverseDet_eq W T hT, ← hd]
  dsimp only [D]
  rw [← neg_one_smul ℝ,
    LinearMap.det_smul, LinearMap.det_prodMap, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hdet : (P.nilradicalLangLinear (P.leviGroup.cartan z)).det =
      (P.nilradicalLangLinear z⁻¹).det := by
    have hc := charpoly_nilradicalLangLinear_cartan_inv P z⁻¹
    rw [map_inv, inv_inv] at hc
    rw [LinearMap.det_eq_sign_charpoly_coeff, LinearMap.det_eq_sign_charpoly_coeff, hc]
  rw [abs_mul, hdet, ← nilradicalLangJacobian, ← nilradicalLangJacobian,
    nilradicalLangJacobian_inv P z, two_mul, Real.exp_add]
  ring

/-- Ambient regularity implies a nonzero transverse determinant for a Levi slice element. -/
theorem weylDenominator_ne_zero_leviSliceRange (hR : R.IsConnectedRealPoints)
    (u : P.leviSliceRange)
    (hu : R.IsRegular ((P.leviSliceRangeEquiv.symm u : R.zeroGroup) : G)) :
    R.isExpLieAlgebra_zeroGroupUnits.weylDenominator P.leviSliceRangeLie
      (u : R.zeroGroupToUnits.range) ≠ 0 := by
  intro hzero
  let z : P.leviSubgroup := ⟨(P.leviSliceRangeEquiv.symm u : R.zeroGroup),
    Subgroup.mem_subgroupOf.mp (P.leviSliceRangeEquiv.symm u).2⟩
  have hD := P.abs_weylDenominator_leviSliceRange (connectedRealPointsInnerType 𝔸 G R hR) u
  change |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator P.leviSliceRangeLie _| =
    (P.nilradicalLangJacobian z * Real.exp (P.rho (P.splitCoord z))) ^ 2 at hD
  rw [hzero, abs_zero] at hD
  apply hu
  apply abs_eq_zero.mp
  change |R.weylDiscriminant (z : G)| = 0
  rw [P.abs_weylDiscriminant_levi hR z, ← hD, zero_mul]

end Langlands.RealReductive.ParabolicPair
