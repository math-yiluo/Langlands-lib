import Langlands.Stabilization.Elliptic.PairEllipticity
import Langlands.Stabilization.Elliptic.PairCocycleProof
import Langlands.Stabilization.Elliptic.RegularTransferReduction

/-! # Ellipticity by taking a product over a Galois orbit -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.LocalDuality Galois
open KottwitzBoundaryProof Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace PairLift

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem fixed_power_lift (b : Choice F H) (w : fixedDual (scAction b)) :
    ∃ (v : fixedDual (torusAction b)) (n : ℕ), 0 < n ∧ toScDual b v.val = w.val ^ n := by
  classical
  obtain ⟨u, hu⟩ := exists_lift b w.val
  have hlc : IsLocallyConstant (fun σ => act b σ u) :=
    (torusAct_locallyConstant b (addPoint b u)).comp (mulPoint b)
  let s := hlc.range_finite.toFinset
  have hs (v : TorusDualPoints b) : v ∈ s ↔ ∃ σ, act b σ u = v := Set.Finite.mem_toFinset _
  have hs' (v : TorusDualPoints b) (hv : v ∈ s) (σ : Γ) : act b σ v ∈ s := by
    obtain ⟨τ, rfl⟩ := (hs v).mp hv
    exact (hs _).mpr ⟨σ * τ, act_mul b σ τ u⟩
  have hone (v : TorusDualPoints b) : act b 1 v = v := by
    apply MonoidHom.ext
    intro x
    change v (ofAdd (torusAction b 1⁻¹ x.toAdd)) = _
    rw [inv_one, map_one]
    rfl
  have hv : (∏ v ∈ s, v) ∈ fixedDual (torusAction b) := by
    intro σ x
    rw [MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
    refine Finset.prod_bij (fun v _ => act b σ⁻¹ v) (fun v hv => hs' v hv _) ?_ ?_ ?_
    · intro v _ v' _ he
      have he' := congrArg (act b σ) he
      rwa [← act_mul, ← act_mul, mul_inv_cancel, hone, hone] at he'
    · intro v hv
      exact ⟨act b σ v, hs' v hv σ, by rw [← act_mul, inv_mul_cancel, hone]⟩
    · intro v _
      change _ = v (ofAdd (torusAction b (σ⁻¹)⁻¹ x))
      rw [inv_inv]
  have hsc (v : TorusDualPoints b) (hv' : v ∈ s) : toScDual b v = w.val := by
    obtain ⟨σ, rfl⟩ := (hs v).mp hv'
    apply MonoidHom.ext
    intro y
    change u (ofAdd (torusAction b σ⁻¹ (b.corootMap K y.toAdd))) = _
    rw [b.corootMap_galois]
    change toScDual b u (ofAdd (scAction b σ⁻¹ y.toAdd)) = _
    rw [hu]
    exact w.property σ⁻¹ y.toAdd
  refine ⟨⟨_, hv⟩, s.card, Finset.card_pos.mpr ⟨act b 1 u, (hs _).mpr ⟨1, rfl⟩⟩, ?_⟩
  change toScDual b (∏ v ∈ s, v) = _
  rw [map_prod, Finset.prod_congr rfl hsc, Finset.prod_const]

private theorem elliptic_of_torsion (b : Choice F H)
    (ht : ∀ v : fixedDual (torusAction b), ∃ m : ℕ, 0 < m ∧ toScDual b v.val ^ m = 1) :
    IsEllipticTorus b := by
  intro q hq
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  let w : fixedDual (scAction b) :=
    ⟨(zpowersHom ℂˣ two).comp q.toAddMonoidHom.toMultiplicative, by
      intro σ x
      change two ^ q (scAction b σ x) = two ^ q x
      rw [hq]⟩
  obtain ⟨v, n, hn, hv⟩ := fixed_power_lift b w
  obtain ⟨m, hm, hm'⟩ := ht v
  rw [hv] at hm'
  apply LinearMap.ext
  intro x
  have hc : ((two ^ q x) ^ n) ^ m = 1 := DFunLike.congr_fun hm' (ofAdd x)
  rw [← pow_mul, ← zpow_natCast, ← zpow_mul] at hc
  have he : (2 : ℂ) ^ (q x * ↑(n * m)) = 1 := by simpa [two] using congrArg Units.val hc
  have hnorm := congrArg norm he
  rw [norm_zpow, Complex.norm_two, norm_one] at hnorm
  have hz := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)).eq_iff.mp
    (hnorm.trans (zpow_zero (2 : ℝ)).symm)
  exact (mul_eq_zero.mp hz).resolve_right (by positivity)

end PairLift

/-- Restriction of a fixed dual torus point to the simply connected preimage
has finite order by comparison with the ambient group. -/
theorem pairEllipticity : PairEllipticityStatement := by
  intro F _ _ G H L R M N hH a b hc f j hj hle he ha
  apply PairLift.elliptic_of_torsion b
  intro v
  let T := CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
  let z := dualPullback a b (T.map f.inv) v.val
  have hz : z ∈ fixedDual (torusAction a) := by
    intro σ x
    have hv : v.val.comp (torusAction b σ).toAddMonoidHom.toMultiplicative = v.val :=
      MonoidHom.ext fun y => v.property σ y.toAdd
    have h := dualPullback_galois a b f.inv σ v.val
    rw [hv] at h
    exact DFunLike.congr_fun h.symm (ofAdd x)
  have hzv : dualPullback b a (T.map f.hom) z = v.val := by
    unfold z
    rw [dualPullback_comp, ← Functor.map_comp, Iso.hom_inv_id, T.map_id, dualPullback_id]
  let : Finite (fixedDual (scAction a)) := (kottwitzGroup_exact a ha).1
  let m := Nat.card (fixedDual (scAction a))
  have hpow : toScDual a (z ^ m) = 1 := by
    erw [map_pow (toScDual a) z m]
    exact congrArg Subtype.val (pow_card_eq_one' (x := fixedToSc a ⟨z, hz⟩))
  have hcomp : j (N.embed b v.val) = M.embed a z := (congrArg (fun u => j (N.embed b u))
    hzv.symm).trans (he z)
  refine ⟨m, Nat.card_pos, ?_⟩
  erw [← map_pow (toScDual b) v.val m]
  apply toScDual_eq_one_of_central N hH b
  intro y hy
  apply hj
  rw [map_mul, map_mul]
  erw [map_pow (N.embed b) v.val m, map_pow j, hcomp, ← map_pow (M.embed a) z m]
  exact (Subgroup.mem_centralizer_iff.mp (hc _ hpow).2 (j y) (hle y hy)).symm

end Langlands.Stabilization.Elliptic
