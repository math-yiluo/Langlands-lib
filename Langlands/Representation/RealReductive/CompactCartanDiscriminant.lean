import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.CompactCartanWeylSubgroup
import Langlands.Representation.RealReductive.CompactSplitJacobian

/-! # The Weyl discriminant of a compact Cartan -/

noncomputable section

open Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- The compact Weyl denominator, in the coordinates of the original Cartan subgroup. -/
def compactCartanDenominator (hh : R.IsCompactCartan h) (t : R.cartanSubgroup h) : ℝ :=
  R.isExpLieAlgebra_compactUnits.weylDenominator (R.cartanLieSubmoduleInCompact h)
    (R.compactCartanRangeEquiv hh t)

private def zeroLieEquiv (hTop : R.zeroGroup = ⊤) :
    R.zeroGroupLieAlgebra ≃ₗ[ℝ] R.lieAlgebra :=
  LinearEquiv.ofBijective R.zeroLieAlgebraInclusion
    ⟨R.zeroLieAlgebraInclusion_injective, fun X => by
      change X ∈ LinearMap.range R.zeroLieAlgebraInclusion
      rw [R.range_zeroLieAlgebraInclusion]
      exact (R.mem_lieZeroGroup_iff_exp X).mpr (by simp [hTop])⟩

private def compactLieEquiv : R.realKAlgebra.toSubmodule ≃ₗ[ℝ] R.compactLieAlgebra :=
  (Submodule.equivMapOfInjective R.lieAlgebra.toSubmodule.subtype
    Subtype.val_injective R.realKAlgebra.toSubmodule).trans
      (LinearEquiv.ofEq _ _ R.compactLieAlgebra_eq_map_realKAlgebra.symm)

private def compactSplitLieEquiv (hTop : R.zeroGroup = ⊤) :
    (R.compactLieAlgebra × R.pSpace) ≃ₗ[ℝ] R.zeroGroupLieAlgebra :=
  ((R.compactLieEquiv.symm.prodCongr (LinearEquiv.refl ℝ R.pSpace)).trans
    (Submodule.prodEquivOfIsCompl R.realKAlgebra.toSubmodule R.pSpace
      R.isCompl_realKAlgebra_pSpace)).trans (R.zeroLieEquiv hTop).symm

private theorem compactSplitLieEquiv_apply (hTop : R.zeroGroup = ⊤)
    (X : R.compactLieAlgebra) (Y : R.pSpace) :
    (R.compactSplitLieEquiv hTop (X, Y) : A) = (X : A) + (Y : A) := by
  let e := R.zeroLieEquiv hTop
  let X' := R.compactLieEquiv.symm X
  change ((e (R.compactSplitLieEquiv hTop (X, Y)) : R.lieAlgebra) : A) = _
  have he : e (R.compactSplitLieEquiv hTop (X, Y)) = (X' : R.lieAlgebra) + Y :=
    e.apply_symm_apply ((X' : R.lieAlgebra) + Y)
  rw [he]
  exact congrArg (· + (Y : A))
    (congrArg (Subtype.val : R.compactLieAlgebra → A) (R.compactLieEquiv.apply_symm_apply X))

private theorem compactSplitLieEquiv_zero (hTop : R.zeroGroup = ⊤) (X : R.compactLieAlgebra) :
    R.compactSplitLieEquiv hTop (X, 0) = R.compactLieInclusion X := by
  apply Subtype.ext
  rw [R.compactSplitLieEquiv_apply]
  exact add_zero _

private theorem compactSplitLieEquiv_mem_cartan (hTop : R.zeroGroup = ⊤)
    (hh : R.IsCompactCartan h) (X : R.compactLieAlgebra) (Y : R.pSpace) :
    R.compactSplitLieEquiv hTop (X, Y) ∈ R.cartanLieSubmoduleInZeroGroup h ↔
      X ∈ R.cartanLieSubmoduleInCompact h ∧ Y = 0 := by
  constructor
  · intro hm
    let e := R.compactSplitLieEquiv hTop
    let X' : R.compactLieAlgebra :=
      ⟨e (X, Y), R.mem_compactLieAlgebra_of_mem_cartanLieSubmoduleInZeroGroup hh hm⟩
    have he : e (X', 0) = e (X, Y) := R.compactSplitLieEquiv_zero hTop X'
    have hY : Y = 0 := (congrArg Prod.snd (e.injective he)).symm
    subst Y
    rw [R.compactSplitLieEquiv_zero hTop] at hm
    exact ⟨hm, rfl⟩
  · rintro ⟨hX, rfl⟩
    rw [R.compactSplitLieEquiv_zero hTop]
    exact hX

private def compactSplitQuotientEquiv (hTop : R.zeroGroup = ⊤) (hh : R.IsCompactCartan h) :
    (R.zeroGroupLieAlgebra ⧸ R.cartanLieSubmoduleInZeroGroup h) ≃ₗ[ℝ]
      ((R.compactLieAlgebra ⧸ R.cartanLieSubmoduleInCompact h) × R.pSpace) := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  let V := R.cartanLieSubmoduleInCompact h
  let e := R.compactSplitLieEquiv hTop
  let f : R.compactLieAlgebra × R.pSpace →ₗ[ℝ] (R.compactLieAlgebra ⧸ V) × R.pSpace :=
    V.mkQ.prodMap LinearMap.id
  have hf (X : R.compactLieAlgebra) (Y : R.pSpace) :
      f (X, Y) = 0 ↔ e (X, Y) ∈ W := by
    rw [R.compactSplitLieEquiv_mem_cartan hTop hh]
    change (Submodule.Quotient.mk X, Y) = (0, 0) ↔ _
    rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero]
  let q := W.liftQ (f.comp e.symm.toLinearMap) (by
    intro Z hZ
    obtain ⟨⟨X, Y⟩, rfl⟩ := e.surjective Z
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (hf X Y).mpr hZ)
  have hq (X : R.compactLieAlgebra) (Y : R.pSpace) :
      q (Submodule.Quotient.mk (e (X, Y))) = f (X, Y) := by
    simp only [q, Submodule.liftQ_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  refine LinearEquiv.ofBijective q ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H Z =>
      obtain ⟨⟨X, Y⟩, rfl⟩ := e.surjective Z
      rw [hq] at hz
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((hf X Y).mp hz)
  · rintro ⟨x, y⟩
    obtain ⟨X, rfl⟩ := Submodule.mkQ_surjective V x
    exact ⟨Submodule.Quotient.mk (e (X, y)), hq X y⟩

private theorem compactSplitQuotientEquiv_mk (hTop : R.zeroGroup = ⊤) (hh : R.IsCompactCartan h)
    (X : R.compactLieAlgebra) (Y : R.pSpace) :
    R.compactSplitQuotientEquiv hTop hh (Submodule.Quotient.mk (R.compactSplitLieEquiv hTop (X, Y))) =
      (Submodule.Quotient.mk X, Y) := by
  change (R.cartanLieSubmoduleInCompact h).mkQ.prodMap LinearMap.id
    ((R.compactSplitLieEquiv hTop).symm (R.compactSplitLieEquiv hTop (X, Y))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- On a compact Cartan, the full discriminant is the compact denominator times
the determinant on the split summand. -/
theorem weylDiscriminant_eq_compactCartanDenominator_mul
    (hTop : R.zeroGroup = ⊤) (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (t : R.cartanSubgroup h) :
    R.weylDiscriminant (t : G) =
      R.compactCartanDenominator hh t *
        R.compactSplitJacobian (R.cartanSubgroupToMaximalCompact hh t) := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  let V := R.cartanLieSubmoduleInCompact h
  let z := R.cartanRangeEquiv h t
  let c := R.compactCartanRangeEquiv hh t
  let k := R.cartanSubgroupToMaximalCompact hh t
  let L : Module.End ℝ R.zeroGroupLieAlgebra :=
    LinearMap.id - (R.isExpLieAlgebra_zeroGroupUnits.adjoint (z : R.zeroGroupToUnits.range)⁻¹).toLinearMap
  let C : Module.End ℝ R.compactLieAlgebra :=
    LinearMap.id - (R.isExpLieAlgebra_compactUnits.adjoint (c : R.compactToUnits.range)⁻¹).toLinearMap
  let P : Module.End ℝ R.pSpace := 1 - R.pSpaceAdjoint k⁻¹
  have hL : W ≤ W.comap L := R.isExpLieAlgebra_zeroGroupUnits.le_comap_of_mem
    (R.isAbelianLieSubgroup_cartanRange hR hh.1) z.property
  have hC : V ≤ V.comap C := R.isExpLieAlgebra_compactUnits.le_comap_of_mem
    (R.isAbelianLieSubgroup_compactCartanRange hR hh) c.property
  let e := R.compactSplitLieEquiv hTop
  have hcomm (X : R.compactLieAlgebra) (Y : R.pSpace) :
      L (e (X, Y)) = e (C X, P Y) := by
    let u : Aˣ := R.toUnits (t : G)
    apply Subtype.ext
    change (e (X, Y) : A) - ((↑u⁻¹ : A) * (e (X, Y) : A) * ↑(u⁻¹)⁻¹) = (e (C X, P Y) : A)
    rw [R.compactSplitLieEquiv_apply, R.compactSplitLieEquiv_apply]
    change (X : A) + (Y : A) - ((↑u⁻¹ : A) * ((X : A) + (Y : A)) * ↑(u⁻¹)⁻¹) =
      ((X : A) - ((↑u⁻¹ : A) * (X : A) * ↑(u⁻¹)⁻¹)) + ((Y : A) -
        (((R.toUnits (k⁻¹ : R.maximalCompact)) : A) * (Y : A) *
          ↑(R.toUnits (k⁻¹ : R.maximalCompact))⁻¹))
    rw [show (k⁻¹ : R.maximalCompact).val = (t : G)⁻¹ from rfl, map_inv]
    noncomm_ring
  let E := R.compactSplitQuotientEquiv hTop hh
  let M := W.mapQ W L hL
  let N := (V.mapQ V C hC).prodMap P
  have hconj : E.conj M = N := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := E.surjective q
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    induction x using Submodule.Quotient.induction_on with
    | H Z =>
      obtain ⟨⟨X, Y⟩, rfl⟩ := e.surjective Z
      change E (Submodule.Quotient.mk (L (e (X, Y)))) =
        N (E (Submodule.Quotient.mk (e (X, Y))))
      rw [hcomm, R.compactSplitQuotientEquiv_mk, R.compactSplitQuotientEquiv_mk]
      rfl
  calc
    _ = R.isExpLieAlgebra_zeroGroupUnits.weylDenominator W z :=
      (R.weylDenominator_cartanRangeEquiv hR hh.1 t).symm
    _ = M.det := transverseDet_eq W L hL
    _ = N.det := (LinearMap.det_conj M E).symm.trans (congrArg LinearMap.det hconj)
    _ = (V.mapQ V C hC).det * R.compactSplitJacobian k⁻¹ := LinearMap.det_prodMap _ _
    _ = _ := by
      rw [R.compactSplitJacobian_inv]
      rw [← transverseDet_eq V C hC]
      rfl

end Langlands.RealReductive.RealReductiveGroup
