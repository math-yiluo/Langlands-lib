import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.EllipticCartanInCompact

/-! # The Weyl discriminant of an elliptic Cartan and its two factors -/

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
def ellipticCompactDenominator (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (t : R.cartanSubgroup h) : ℝ :=
  R.isExpLieAlgebra_compactUnits.weylDenominator (R.cartanLieSubmoduleInCompact h)
    (R.ellipticRangeEquiv hR hh t)

/-- The polar summand after removing the split center. -/
abbrev zeroPolarSpace : Submodule ℝ R.lieAlgebra := R.pSpace ⊓ R.lieZeroGroup

/-- The compact adjoint action on the polar summand of the zero Lie algebra. -/
def zeroPolarAdjoint (k : R.maximalCompact) : Module.End ℝ R.zeroPolarSpace :=
  (R.adjoint (k : G)).toLinearMap.restrict (fun _ hX =>
    ⟨R.adjoint_mem_pSpace' k hX.1, R.adjoint_mem_lieZeroGroup _ hX.2⟩)

theorem continuous_zeroPolarAdjoint_apply (X : R.zeroPolarSpace) :
    Continuous fun k => R.zeroPolarAdjoint k X := by
  have hu : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
    R.isEmbedding.continuous.comp continuous_subtype_val
  have hc : Continuous fun k : R.maximalCompact => (R.zeroPolarAdjoint k X : A) :=
    ((Units.continuous_val.comp hu).mul continuous_const).mul
      (Units.continuous_val.comp hu.inv)
  exact Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    (Topology.IsEmbedding.subtypeVal.continuous_iff.mpr hc)

/-- The transverse determinant on polar directions of the zero group. -/
def zeroPolarDet (k : R.maximalCompact) : ℝ := LinearMap.det (1 - R.zeroPolarAdjoint k)

open private continuous_det_of_continuous_apply from Langlands.Representation.RealReductive.CompactSplitJacobian

theorem continuous_zeroPolarDet : Continuous R.zeroPolarDet :=
  continuous_det_of_continuous_apply _ fun X => continuous_const.sub (R.continuous_zeroPolarAdjoint_apply X)

private def ellipticSplitLieEquiv :
    (R.compactLieAlgebra × R.zeroPolarSpace) ≃ₗ[ℝ] R.zeroGroupLieAlgebra := by
  let e := Submodule.prodEquivOfIsCompl R.realKAlgebra.toSubmodule R.pSpace R.isCompl_realKAlgebra_pSpace
  let f : R.compactLieAlgebra × R.zeroPolarSpace →ₗ[ℝ] R.zeroGroupLieAlgebra :=
    { toFun := fun z => ⟨(z.1 : A) + (z.2 : A), by
        refine R.zeroGroupLieAlgebra.add_mem (R.compactLieAlgebra_le_zeroGroupLieAlgebra z.1.property) ?_
        have hZ : (z.2 : R.lieAlgebra) ∈ LinearMap.range R.zeroLieAlgebraInclusion := by
          rw [R.range_zeroLieAlgebraInclusion]; exact z.2.property.2
        obtain ⟨Z,hZ⟩ := hZ
        exact (congrArg (fun x : R.lieAlgebra => (x : A)) hZ) ▸ Z.property⟩
      map_add' := fun x y => Subtype.ext (add_add_add_comm _ _ _ _)
      map_smul' := fun r x => Subtype.ext (smul_add r (x.1 : A) (x.2 : A)).symm }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨X,Y⟩ he
    obtain ⟨Z,hZ,hZX⟩ := (show (X : A) ∈ R.realKAlgebra.toSubmodule.map R.lieAlgebra.toSubmodule.subtype by
      rw [← R.compactLieAlgebra_eq_map_realKAlgebra]; exact X.property)
    have he' : (X : A) + (Y : A) = 0 := congrArg Subtype.val he
    have hz : e (⟨Z,hZ⟩,⟨Y,Y.property.1⟩) = e 0 := by
      rw [map_zero]
      apply Subtype.ext
      change (Z : A) + (Y : A) = 0
      exact (congrArg (· + (Y : A)) hZX).trans he'
    have h0 := e.injective hz
    exact Prod.ext (Subtype.ext (hZX.symm.trans (congrArg (fun z => (z.1 : A)) h0)))
      (Subtype.ext (congrArg (fun z => (z.2 : R.lieAlgebra)) h0))
  · intro Z
    obtain ⟨⟨X,Y⟩, he⟩ := e.surjective (R.zeroLieAlgebraInclusion Z)
    change (X : R.lieAlgebra) + Y = R.zeroLieAlgebraInclusion Z at he
    have hY : (Y : R.lieAlgebra) ∈ R.lieZeroGroup := by
      rw [eq_sub_of_add_eq' he]
      exact R.lieZeroGroup.sub_mem (R.zeroLieAlgebraInclusion_mem_lieZeroGroup Z)
        (R.realKAlgebra_le_lieZeroGroup X.property)
    have hX : (X : A) ∈ R.compactLieAlgebra := by
      rw [R.compactLieAlgebra_eq_map_realKAlgebra]; exact ⟨X, X.property, rfl⟩
    exact ⟨(⟨X,hX⟩,⟨Y,Y.property,hY⟩), Subtype.ext (congrArg (fun x : R.lieAlgebra => (x : A)) he)⟩

private theorem ellipticSplitLieEquiv_apply (X : R.compactLieAlgebra) (Y : R.zeroPolarSpace) :
    (R.ellipticSplitLieEquiv (X, Y) : A) = (X : A) + (Y : A) := rfl

private theorem ellipticSplitLieEquiv_zero (X : R.compactLieAlgebra) :
    R.ellipticSplitLieEquiv (X, 0) = R.compactLieInclusion X := by
  apply Subtype.ext
  rw [R.ellipticSplitLieEquiv_apply]
  exact add_zero _

private theorem ellipticSplitLieEquiv_mem_cartan
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (X : R.compactLieAlgebra) (Y : R.zeroPolarSpace) :
    R.ellipticSplitLieEquiv (X, Y) ∈ R.cartanLieSubmoduleInZeroGroup h ↔
      X ∈ R.cartanLieSubmoduleInCompact h ∧ Y = 0 := by
  constructor
  · intro hm
    let e := R.ellipticSplitLieEquiv
    let X' : R.compactLieAlgebra :=
      ⟨e (X, Y), R.elliptic_mem_compactLieAlgebra hR hh hm⟩
    have he : e (X', 0) = e (X, Y) := R.ellipticSplitLieEquiv_zero X'
    have hY : Y = 0 := (congrArg Prod.snd (e.injective he)).symm
    subst Y
    rw [R.ellipticSplitLieEquiv_zero] at hm
    exact ⟨hm, rfl⟩
  · rintro ⟨hX, rfl⟩
    rw [R.ellipticSplitLieEquiv_zero]
    exact hX

private def ellipticSplitQuotientEquiv (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    (R.zeroGroupLieAlgebra ⧸ R.cartanLieSubmoduleInZeroGroup h) ≃ₗ[ℝ]
      ((R.compactLieAlgebra ⧸ R.cartanLieSubmoduleInCompact h) × R.zeroPolarSpace) := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  let V := R.cartanLieSubmoduleInCompact h
  let e := R.ellipticSplitLieEquiv
  let f : R.compactLieAlgebra × R.zeroPolarSpace →ₗ[ℝ] (R.compactLieAlgebra ⧸ V) × R.zeroPolarSpace :=
    V.mkQ.prodMap LinearMap.id
  have hf (X : R.compactLieAlgebra) (Y : R.zeroPolarSpace) :
      f (X, Y) = 0 ↔ e (X, Y) ∈ W := by
    rw [R.ellipticSplitLieEquiv_mem_cartan hR hh]
    change (Submodule.Quotient.mk X, Y) = (0, 0) ↔ _
    rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero]
  let q := W.liftQ (f.comp e.symm.toLinearMap) (by
    intro Z hZ
    obtain ⟨⟨X, Y⟩, rfl⟩ := e.surjective Z
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (hf X Y).mpr hZ)
  have hq (X : R.compactLieAlgebra) (Y : R.zeroPolarSpace) :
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

private theorem ellipticSplitQuotientEquiv_mk (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (X : R.compactLieAlgebra) (Y : R.zeroPolarSpace) :
    R.ellipticSplitQuotientEquiv hR hh (Submodule.Quotient.mk (R.ellipticSplitLieEquiv (X, Y))) =
      (Submodule.Quotient.mk X, Y) := by
  change (R.cartanLieSubmoduleInCompact h).mkQ.prodMap LinearMap.id
    ((R.ellipticSplitLieEquiv).symm (R.ellipticSplitLieEquiv (X, Y))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- On an elliptic Cartan, the full discriminant is the compact denominator times
the determinant on the split summand. -/
theorem weylDiscriminant_eq_ellipticCompactDenominator_mul
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (t : R.cartanSubgroup h) :
    R.weylDiscriminant (t : G) =
      R.ellipticCompactDenominator hR hh t *
        R.zeroPolarDet (R.ellipticToK hR hh t)⁻¹ := by
  let W := R.cartanLieSubmoduleInZeroGroup h
  let V := R.cartanLieSubmoduleInCompact h
  let z := R.cartanRangeEquiv h t
  let c := R.ellipticRangeEquiv hR hh t
  let k := R.ellipticToK hR hh t
  let L : Module.End ℝ R.zeroGroupLieAlgebra :=
    LinearMap.id - (R.isExpLieAlgebra_zeroGroupUnits.adjoint (z : R.zeroGroupToUnits.range)⁻¹).toLinearMap
  let C : Module.End ℝ R.compactLieAlgebra :=
    LinearMap.id - (R.isExpLieAlgebra_compactUnits.adjoint (c : R.compactToUnits.range)⁻¹).toLinearMap
  let P : Module.End ℝ R.zeroPolarSpace := 1 - R.zeroPolarAdjoint k⁻¹
  have hL : W ≤ W.comap L := R.isExpLieAlgebra_zeroGroupUnits.le_comap_of_mem
    (R.isAbelianLieSubgroup_cartanRange hR hh.1.1) z.property
  have hC : V ≤ V.comap C := R.isExpLieAlgebra_compactUnits.le_comap_of_mem
    (R.isAbelianLieSubgroup_ellipticRange hR hh) c.property
  let e := R.ellipticSplitLieEquiv
  have hcomm (X : R.compactLieAlgebra) (Y : R.zeroPolarSpace) :
      L (e (X, Y)) = e (C X, P Y) := by
    let u : Aˣ := R.toUnits (t : G)
    apply Subtype.ext
    change (e (X, Y) : A) - ((↑u⁻¹ : A) * (e (X, Y) : A) * ↑(u⁻¹)⁻¹) = (e (C X, P Y) : A)
    rw [R.ellipticSplitLieEquiv_apply, R.ellipticSplitLieEquiv_apply]
    change (X : A) + (Y : A) - ((↑u⁻¹ : A) * ((X : A) + (Y : A)) * ↑(u⁻¹)⁻¹) =
      ((X : A) - ((↑u⁻¹ : A) * (X : A) * ↑(u⁻¹)⁻¹)) + ((Y : A) -
        (((R.toUnits (k⁻¹ : R.maximalCompact)) : A) * (Y : A) *
          ↑(R.toUnits (k⁻¹ : R.maximalCompact))⁻¹))
    rw [show (k⁻¹ : R.maximalCompact).val = (t : G)⁻¹ from rfl, map_inv]
    noncomm_ring
  let E := R.ellipticSplitQuotientEquiv hR hh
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
      rw [hcomm, R.ellipticSplitQuotientEquiv_mk, R.ellipticSplitQuotientEquiv_mk]
      rfl
  calc
    _ = R.isExpLieAlgebra_zeroGroupUnits.weylDenominator W z :=
      (R.weylDenominator_cartanRangeEquiv hR hh.1.1 t).symm
    _ = M.det := transverseDet_eq W L hL
    _ = N.det := (LinearMap.det_conj M E).symm.trans (congrArg LinearMap.det hconj)
    _ = (V.mapQ V C hC).det * R.zeroPolarDet k⁻¹ := LinearMap.det_prodMap _ _
    _ = _ := by
      rw [← transverseDet_eq V C hC]
      rfl

end Langlands.RealReductive.RealReductiveGroup
