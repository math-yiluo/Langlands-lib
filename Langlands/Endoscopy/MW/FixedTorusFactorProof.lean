import Langlands.Endoscopy.MW.FixedTorusFactor
import Langlands.GroupScheme.Reductive.RootScalingAutomorphism
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof

/-! # Factoring fixed torus points by simple root coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FixedTorus
variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : SplitPinning G)

private def coord : rationalPoints P.torus.toGrp →* (P.base.support → kˣ) :=
  (splitTorus.affinePointsEquiv P.base.support (𝟙 (Spec (CommRingCat.of k)))).toMonoidHom.comp
    (rationalPoints.map (CommGroupScheme.groupHom P.rootScalingProjection))

private theorem eval (x : rationalPoints P.torus.toGrp) (i : P.base.support) :
    coord P x i = Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))
      (x ≫ (CommGroupScheme.groupHom (P.rootDatum.root i)).hom.hom) := by
  change Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))
    ((x ≫ (CommGroupScheme.groupHom P.rootScalingProjection).hom.hom) ≫
      (CommGroupScheme.groupHom (splitTorus.proj _ P.base.support i)).hom.hom) = _
  rw [Category.assoc, ← P.rootScalingProjection_coordinate i]
  rfl

private theorem permute (a : P.Iso P) (j : P.base.support) :
    ∃ i, ∀ x, coord P (rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) x) j =
      coord P x i := by
  let i : P.base.support := ⟨a.indexEquiv.symm j, (a.simple_iff _).mpr (by
    rw [Equiv.apply_symm_apply]; exact j.property)⟩
  refine ⟨i, fun x => ?_⟩
  have h : a.torusIso.hom ≫ P.rootDatum.root j = P.rootDatum.root i := by
    have he : a.indexEquiv i = j := a.indexEquiv.apply_symm_apply j
    rw [← he, ← a.root_eq, characterLattice.congr_apply, Iso.hom_inv_id_assoc]
  rw [eval, eval, rationalPoints.map_apply, Category.assoc, ← h]
  rfl

private theorem lift [IsAlgClosed k] (b : P.base.support → kˣ) : ∃ u, coord P u = b := by
  let e := splitTorus.affinePointsEquiv P.base.support (𝟙 (Spec (CommRingCat.of k)))
  let : Smooth P.torus.toGrp.X.hom := P.isSplitTorus.smooth
  let : Smooth P.rootScalingTorus.toGrp.X.hom := P.rootScalingTorus_isSplit.smooth
  obtain ⟨u, hu⟩ := Lie.exists_rational_lift_of_mem_range
    (CommGroupScheme.groupHom P.rootScalingProjection) (e.symm b)
    (P.rootScalingProjection_fppf.2.1.surj _)
  exact ⟨u, (congrArg e hu).trans (e.apply_symm_apply b)⟩

private theorem central (x : rationalPoints P.torus.toGrp) (hx : coord P x = 1) :
    rationalPoints.map P.inclusion x ∈ Subgroup.center (rationalPoints G) := by
  let e := splitTorus.affinePointsEquiv P.base.support (𝟙 (Spec (CommRingCat.of k)))
  let q := CommGroupScheme.groupHom P.rootScalingProjection
  have hq : x ≫ q.hom.hom = 1 := e.injective (hx.trans (map_one e).symm)
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp ((mem_range_kernelι_iff q x).mpr hq)
  apply Subgroup.mem_center_iff.mpr
  intro g
  have hc := P.rootScalingProjection_kernel_central _ y _ (𝟙 _) g
  simp only [Grp.comp_hom_hom, Category.id_comp] at hc
  rw [rationalPoints.map_apply, ← hy, Category.assoc]
  exact hc.symm.eq

end FixedTorus

open FixedTorus

theorem fixedTorusFactor : FixedTorusFactorStatement.{u} := by
  intro k _ _ G _ P a n hn f t ht
  have root : ∀ x : kˣ, ∃ y : kˣ, y ^ n = x := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) hn
    have hne : y ≠ 0 := fun h => x.ne_zero (by rw [← hy, h, zero_pow hn.ne'])
    exact ⟨Units.mk0 y hne, Units.ext (by simpa using hy)⟩
  choose R hR using root
  obtain ⟨u, hu⟩ := lift P (fun j => R (coord P t j))
  have hfixed : ∀ m : ℕ, coord P (f^[m] u) = fun j => R (coord P t j) := by
    intro m
    induction m with
    | zero => exact hu
    | succ m ih =>
      funext j
      obtain ⟨i, hi⟩ := permute P a j
      have hji : coord P t j = coord P t i := by
        exact (congrArg (fun x => coord P x j) ht.symm).trans (hi t)
      rw [Function.iterate_succ_apply', hi, ih, hji]
  refine ⟨u, central P _ ?_⟩
  rw [map_mul, map_inv, map_prod, Finset.prod_congr rfl (fun m _ => hfixed m),
    Finset.prod_const, Finset.card_range]
  have hp : (fun j => R (coord P t j)) ^ n = coord P t := funext fun j => hR _
  rw [hp, mul_inv_cancel]

end Langlands.Endoscopy.MW
