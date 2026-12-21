import Langlands.Endoscopy.Weighted.CoverModelReduction
import Langlands.Endoscopy.Weighted.CoverSectionFibers

/-! # Étale product fibres on the actual integral subgroups -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverProduct

open GroupScheme CentralProjection SimultaneousTransfer ModelReduction
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] actualDescentPointTop

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {Z H G : GroupScheme (Spec (CommRingCat.of F))}
    {z : Z ⟶ G} {i : H ⟶ G} {O : LocalFieldIntegralModel F Z}
    {N : LocalFieldIntegralModel F H} {M : LocalFieldIntegralModel F G}
    (iz : O.Hom M z) (ih : N.Hom M i) (hz : IsCentral z) (hc : IsCentral iz.hom)

private theorem map_first (a : rationalPoints Z) (ha : a ∈ O.congruenceSubgroup)
    (iz : O.Hom M z) : rationalPoints.map z a ∈ M.congruenceSubgroup := by
  obtain ⟨x, hx, rfl⟩ := (O.mem_congruenceSubgroup _).mp ha
  rw [← iz.integralPointMap_naturality, first_iff, iz.reduction_naturality, hx, map_one]

private theorem map_product (x : O.integralSections) (y : N.integralSections) :
    M.integralPointMap (multiply iz.hom ih.hom hc _ (x, y)) =
      multiply z i hz _ (O.integralPointMap x, N.integralPointMap y) := by
  change M.integralPointMap (rationalPoints.map iz.hom x * rationalPoints.map ih.hom y) =
    rationalPoints.map z (O.integralPointMap x) * rationalPoints.map i (N.integralPointMap y)
  rw [map_mul, iz.integralPointMap_naturality, ih.integralPointMap_naturality]

/-- Passing from sections to generic points preserves the complete fibre over an integral point. -/
private def integralPairs (t : M.integralSections) :
    {q : O.integralSections × N.integralSections // multiply iz.hom ih.hom hc _ q = t} ≃
      {p : rationalPoints Z × rationalPoints H // p.1 ∈ O.integralPoints ∧
        p.2 ∈ N.integralPoints ∧ multiply z i hz _ p = M.integralPointMap t} where
  toFun q := ⟨(O.integralPointMap q.val.1, N.integralPointMap q.val.2),
    ⟨q.val.1, rfl⟩, ⟨q.val.2, rfl⟩, by rw [← map_product iz ih hz hc, Prod.mk.eta, q.property]⟩
  invFun p := by
    let x := (sections O).symm ⟨p.val.1, p.property.1⟩
    let y := (sections N).symm ⟨p.val.2, p.property.2.1⟩
    refine ⟨(x, y), M.integralPointMap_injective ?_⟩
    rw [map_product iz ih hz hc, show O.integralPointMap x = p.val.1 from sections_symm_val _ _,
      show N.integralPointMap y = p.val.2 from sections_symm_val _ _, Prod.mk.eta, p.property.2.2]
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext ((sections O).symm_apply_apply q.val.1) ((sections N).symm_apply_apply q.val.2)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (sections_symm_val O ⟨_, p.property.1⟩)
      (sections_symm_val N ⟨_, p.property.2.1⟩)

variable [IsAffineHom G.X.hom] [IsAffineHom Z.X.hom] [IsAffineHom H.X.hom]

/-- The étale product on models supplies the required coordinates on integral subgroups. -/
theorem integralFibers (hfin : IsFinite (prodHom iz.hom ih.hom (hc.commute_values _)).hom.hom.left)
    (het : Etale (prodHom iz.hom ih.hom (hc.commute_values _)).hom.hom.left)
    (g : ModelReduction M) (a : ModelReduction O) (b : ModelReduction N) :
    EtaleProductFibers 𝓂[F] g.data a.data b.data (multiply z i hz _) := by
  unfold EtaleProductFibers
  simp only [← OpenSubgroup.mem_toSubgroup, g.first, a.first, b.first]
  constructor
  · intro x hx y hy
    exact M.congruenceSubgroup.mul_mem (map_first x hx iz) (map_first y hy ih)
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (M.mem_congruenceSubgroup t).mp ht
  obtain ⟨B, inst, alg, hB, e, c, he⟩ := sectionCoordinates (k := 𝓀[F])
    iz.hom ih.hom hc hfin het s hs
  let d : {q : O.integralSections × N.integralSections // multiply iz.hom ih.hom hc _ q = s} ≃
      {p : rationalPoints Z × rationalPoints H // p.1 ∈ a.data.integral ∧
        p.2 ∈ b.data.integral ∧ multiply z i hz _ p = M.integralPointMap s} :=
    (integralPairs iz ih hz hc s).trans (Equiv.subtypeEquivRight (fun p => by
      simp only [← OpenSubgroup.mem_toSubgroup, a.integral, b.integral]))
  refine ⟨B, inst, alg, hB, d.symm.trans e, c, ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := d.surjective p
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  change _ ↔ O.integralPointMap q.val.1 ∈ O.congruenceSubgroup ∧
    N.integralPointMap q.val.2 ∈ N.congruenceSubgroup
  rw [first_iff, first_iff]
  exact he q

end Langlands.Endoscopy.Weighted.RationalLie.CoverProduct
