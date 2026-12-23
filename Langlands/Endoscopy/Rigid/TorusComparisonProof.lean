import Langlands.Endoscopy.Rigid.TorusComparisonRegular
import Langlands.Endoscopy.Rigid.IsocrystalTorusStatement

/-! # Comparison of Kottwitz and Kaletha classes for a torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : UExtension F K} {E : DExtension F K} {f : W.carrier →* E.carrier}
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}
  {Z Z' : GroupScheme (Spec (CommRingCat.of F))}

private def toFull (W : UExtension F K) (z : Z ⟶ T.toGrp) :
    SchemeRigidH1 W z → SchemeRigidH1 W (𝟙 T.toGrp) :=
  schemeMap W z (𝟙 T.toGrp) (𝟙 T.toGrp) z (by simp)

private def mapFull (W : UExtension F K) (p : T ⟶ S) :
    SchemeRigidH1 W (𝟙 T.toGrp) → SchemeRigidH1 W (𝟙 S.toGrp) :=
  schemeMap W (𝟙 T.toGrp) (𝟙 S.toGrp) (CommGroupScheme.groupHom p)
    (CommGroupScheme.groupHom p) (by simp)

private theorem toFull_map (z : Z ⟶ T.toGrp) (z' : Z' ⟶ S.toGrp) (p : T ⟶ S) (g : Z ⟶ Z')
    (h : z ≫ CommGroupScheme.groupHom p = g ≫ z') (x : SchemeRigidH1 W z) :
    toFull W z' (schemeMap W z z' (CommGroupScheme.groupHom p) g h x) =
      mapFull W p (toFull W z x) := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  apply Quotient.sound
  refine ⟨1, fun w => ?_⟩
  let A := CommAlgCat.of F K
  let p' := affinePointsTarget T.toGrp (CommGroupScheme.groupHom p) A
  change p' (affinePointsTarget T.toGrp (𝟙 T.toGrp) A (c.val.val w)) =
    (1 : affinePoints S.toGrp A)⁻¹ *
      affinePointsTarget S.toGrp (𝟙 S.toGrp) A (p' (c.val.val w)) *
        w • (1 : affinePoints S.toGrp A)
  rw [basicTorus_id, basicTorus_id, smul_one, inv_one, one_mul, mul_one]

private theorem mapFull_id (x : SchemeRigidH1 W (𝟙 S.toGrp)) : mapFull W (𝟙 S) x = x := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  apply Quotient.sound
  refine ⟨1, fun w => ?_⟩
  let A := CommAlgCat.of F K
  change c.val.val w = (1 : affinePoints S.toGrp A)⁻¹ *
    affinePointsTarget S.toGrp (𝟙 S.toGrp) A (c.val.val w) * w • (1 : affinePoints S.toGrp A)
  rw [basicTorus_id, smul_one, inv_one, one_mul, mul_one]

private theorem mapFull_comparison (hf : IsPushoutMap W E f) {κ : KottwitzTorusFamily E}
    (hk : IsKottwitzTorusFamily E κ) (hT : IsTorus T.toGrp) (hS : IsTorus S.toGrp)
    (p : T ⟶ S) (y : Ylat F K T) :
    mapFull W p (comparisonMap hf (𝟙 T.toGrp) (κ T hT y)) =
      comparisonMap hf (𝟙 S.toGrp) (κ S hS (latticeMap p y)) := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep (κ T hT y)
  have he := hk.natural T S hT hS p y c (mapBasicTorus E p c) hc (fun _ => rfl)
  rw [← he, ← hc]
  rfl

/-- Proposition 3.2 of Kaletha, *Rigid inner forms vs isocrystals*. -/
theorem torusComparison : TorusComparisonStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W E f hf iota κ hi hk X hx y N hs ybar yt hy ht
  obtain ⟨T, p, b, hT, hsT, hb, hp⟩ := regularTorusLift hx.isTorus N hs y
  let n := (N : Subgroup (K ≃ₐ[F] K)).index
  have hn : 0 < n := Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N)
  let A := torusTorsionObject T n
  have hA : A.IsValid K := torusTorsionObject_valid hT hn
  let v := normDifference N (b 1)
  obtain ⟨t, ht'⟩ := normDifference_torsion N A.q (b 1) v (latticeMap_mul n v).symm
  have hreg := comparison_regular N hf hi hk hT hsT b hb hA t ht'
  -- Map both objects to the same torsion subgroup of the target torus.
  obtain ⟨a, ha, r, g, g', hz, hq, hz', hq'⟩ := hx.common_multiple p n
  let B := torusTorsionObject X.S (a * n)
  have hB : B.IsValid K := torusTorsionObject_valid hx.isTorus (Nat.mul_pos ha hn)
  change (n : ℤ) • ybar = latticeMap X.q (normDifference N y) at hy
  have hr : (n : ℤ) • latticeMap r ybar = latticeMap B.q (normDifference N y) := by
    rw [← map_zsmul, hy, ← latticeMap_comp_apply, hq, Category.id_comp]
    rfl
  obtain ⟨u, hu⟩ := normDifference_torsion N B.q y (latticeMap r ybar) hr
  -- Their representatives agree after multiplication by n, hence already integrally.
  have hv : latticeMap (p ≫ ((a : ℤ) • 𝟙 X.S)) v = latticeMap r ybar := by
    apply ylat_smul_injective hx.isTorus (n := (n : ℤ)) (by exact_mod_cast hn.ne')
    change (n : ℤ) • latticeMap (p ≫ ((a : ℤ) • 𝟙 X.S)) v = (n : ℤ) • latticeMap r ybar
    rw [hr, ← map_zsmul, ← latticeMap_mul n v, ← latticeMap_comp_apply]
    refine (congrArg (fun m : T ⟶ X.S => latticeMap m v) hq').trans ?_
    refine (latticeMap_comp_apply p B.q v).trans (congrArg (latticeMap B.q) ?_)
    exact (normDifference_map N p (b 1)).trans (congrArg (normDifference N) hp)
  have h1 := hi.natural X B hx hB (𝟙 X.S) r g hz hq yt u ybar ht.symm hu
  have h2 := hi.natural A B hA hB p (p ≫ ((a : ℤ) • 𝟙 X.S)) g' hz' hq' t u v ht'
    ((congrArg (YbarPlus.mk B.q) hv).trans hu)
  calc
    toFull W X.z (iota X hx yt) = toFull W B.z (iota B hB u) := by
      rw [h1, toFull_map, mapFull_id]
    _ = mapFull W p (toFull W A.z (iota A hA t)) := by rw [h2, toFull_map]
    _ = mapFull W p (comparisonMap hf (𝟙 T.toGrp) (κ T hT (b 1))) := congrArg _ hreg
    _ = comparisonMap hf (𝟙 X.S.toGrp) (κ X.S hx.isTorus y) := by
      rw [mapFull_comparison hf hk hT hx.isTorus, hp]

end Langlands.Endoscopy.Rigid
