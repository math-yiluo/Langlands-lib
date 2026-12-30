import Langlands.HarmonicAnalysis.AdjointInnerHaarStatement
import Langlands.GroupScheme.CentralIsogeny.KernelTorsion
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.CocycleTorsor
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.Analysis.Local.ModularCharacterTriviality

/-!
# Haar invariance for rational adjoint points

A positive power of every adjoint point lifts to a rational point of the group.
Unimodularity gives Haar invariance for the lifted power, hence for the original
automorphism by multiplicativity of the Haar character.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarmonicAnalysis

section Algebraic

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- A positive power of each rational point lifts through a central isogeny. -/
private theorem central_power {q : G ⟶ H} (hq : IsCentralIsogeny q) (m : rationalPoints H) :
    ∃ N : ℕ, 0 < N ∧ ∃ g : rationalPoints G, g ≫ q.hom.hom = m ^ N := by
  obtain ⟨N, hN, hk⟩ := hq.exists_pow_eq_one_kernel
  have hpow {T : Over (Spec (CommRingCat.of F))} (x y : T ⟶ G.X)
      (h : x ≫ q.hom.hom = y ≫ q.hom.hom) : x ^ N = y ^ N := by
    let z := x * y⁻¹
    have hz : z ≫ q.hom.hom = 1 := by
      rw [show z = x * y⁻¹ from rfl, MonObj.mul_comp, GrpObj.inv_comp, h, mul_inv_cancel]
    have hcomm : Commute z y := commute_of_mem_center (hq.mem_center_of_comp_eq_one hz) _
    have hkz : z ^ N = 1 := by
      obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp ((mem_range_kernelι_iff q z).mpr hz)
      rw [← hw, ← MonObj.pow_comp, hk T w, MonObj.one_comp]
    rw [show x = z * y from (inv_mul_cancel_right x y).symm, hcomm.mul_pow, hkz, one_mul]
  have := hq.flat
  have := hq.surjective
  have := hq.isFinite
  have : EffectiveEpi q.hom.hom.left := inferInstance
  let a : G.X ⟶ G.X := (𝟙 G.X) ^ N
  obtain ⟨b, hb⟩ := CocycleTorsor.exists_desc q.hom.hom a (fun x y h => by
    simp only [a, MonObj.comp_pow, Category.comp_id]
    exact hpow x y h)
  have he : b ≫ q.hom.hom = (𝟙 H.X) ^ N := by
    apply CocycleTorsor.hom_ext_of_effectiveEpi q.hom.hom
    rw [← Category.assoc, hb, MonObj.comp_pow, Category.comp_id]
    simp only [a, MonObj.pow_comp, Category.id_comp]
  refine ⟨N, hN, m ≫ b, ?_⟩
  rw [Category.assoc, he, MonObj.comp_pow, Category.comp_id]

/-- Lift a power through the restriction of the adjoint quotient to the derived group. -/
private theorem adjoint_power {p : G ⟶ H} (hp : IsAdjointQuotient p) (m : rationalPoints H) :
    ∃ N : ℕ, 0 < N ∧ ∃ g : rationalPoints G, g ≫ p.hom.hom = m ^ N := by
  let := hp.isConnectedReductive.isAffineHom
  let := hp.isConnectedReductive.smooth
  let := hp.surjective
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F G
  have hs := hp.isAdjoint.isSemisimple
  have hid : IsDerivedSubgroup (𝟙 H) :=
    ⟨(derivedSubgroup_total_admissible H).1,
      (SubgroupFunctor.range_id H).trans (semisimplePerfect F H hs).symm⟩
  have hq : IsCentralIsogeny (d ≫ p) := by
    have hcomp : d ≫ p = hd.map hid p := by
      simpa only [Category.comp_id] using (hd.map_comp hid p).symm
    rw [hcomp]
    exact hd.isCentralIsogeny_map hid p hp.isConnectedReductive hs.isConnectedReductive
      hp.kernelCenter.isCentral
  obtain ⟨N, hN, g, hg⟩ := central_power hq m
  refine ⟨N, hN, g ≫ d.hom.hom, ?_⟩
  rw [Category.assoc]
  exact hg

end Algebraic

open Measure

/-- At a fixed rational point the action is induced by an endomorphism of the scheme. -/
private theorem continuous_act_point {F : Type u} [Field F] [TopologicalSpace F]
    {G Gad : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (a : AutomorphicAction Gad G) (m : rationalPoints Gad) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    Continuous (a.act m) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let t := Over.mkIdTerminal (X := Spec (CommRingCat.of F))
  let b : G.X ⟶ G.X := a.act (t.from G.X ≫ m) (𝟙 G.X)
  have h : (fun x : rationalPoints G => x ≫ b) = a.act m := by
    funext x
    change x ≫ a.act _ (𝟙 G.X) = _
    rw [a.naturality, Category.comp_id, ← Category.assoc,
      t.hom_ext (x ≫ t.from G.X) (𝟙 _), Category.id_comp]
  rw [← h]
  exact continuous_rationalPointMap F b

/-- Adjoint inner automorphisms preserve every Haar measure on the rational points. -/
theorem adjointInnerHaar : AdjointInnerHaarStatement.{u} := by
  intro F _ _ _ _ G H p hp
  have := hp.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hp.isConnectedReductive.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have := rationalPoint_isTopologicalGroup F G
  have := rationalPoint_locallyCompactSpace F G
  have := rationalPoint_t2Space F G
  have := rationalPoint_secondCountableTopology F G
  intro _ _ dg _ m
  let e : rationalPoints H → (rationalPoints G ≃ₜ* rationalPoints G) := fun t =>
    { hp.innerAction.pointAut _ t with
      continuous_toFun := continuous_act_point hp.innerAction t
      continuous_invFun := continuous_act_point hp.innerAction t⁻¹ }
  let c : rationalPoints H →* ℝ≥0 :=
    { toFun := fun t => mulEquivHaarChar (e t)
      map_one' := by
        rw [show e 1 = ContinuousMulEquiv.refl _ from
          ContinuousMulEquiv.ext (fun x => hp.innerAction.act_one_left x)]
        exact mulEquivHaarChar_refl
      map_mul' := fun s t => by
        rw [show e (s * t) = (e t).trans (e s) from
          ContinuousMulEquiv.ext (fun x => hp.innerAction.act_mul_left _ _ x),
          mulEquivHaarChar_trans, mul_comm] }
  obtain ⟨N, hN, g, hg⟩ := adjoint_power hp m
  have hmap : dg.map (e (m ^ N)) = dg := by
    rw [← hg]
    change dg.map (hp.innerAction.act (g ≫ p.hom.hom)) = dg
    rw [show hp.innerAction.act (g ≫ p.hom.hom) = (· * g⁻¹) ∘ (g * ·) from
      funext (hp.innerAction_act_lift g),
      ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self]
    have := Plancherel.rationalPoints_nonarchimedeanGroup G
    have hmod := Aubert.General.RationalPointFamily.rationalReductiveUnimodularity
      F G hp.isConnectedReductive standardCocharacter
    have := Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one hmod dg
    exact map_mul_right_eq_self dg _
  have hchar : mulEquivHaarChar (e m) = 1 := by
    change c m = 1
    apply (pow_eq_one_iff_of_nonneg (by positivity) hN.ne').mp
    rw [← map_pow]
    change mulEquivHaarChar (e (m ^ N)) = 1
    rw [mulEquivHaarChar_eq dg]
    simp only [hmap, haarScalarFactor_self]
  have hm := mulEquivHaarChar_smul_map dg (e m)
  rw [hchar, one_smul] at hm
  exact hm

end Langlands.HarmonicAnalysis
