import Langlands.Covering.KazhdanPatterson.RootLiftConjugation
import Langlands.Covering.KazhdanPatterson.TypeAWeylCoxeter
import Langlands.Covering.KazhdanPatterson.UnipotentLifts

/-! # Braid relations for the canonical type A Weyl lifts -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (monomialRepresentative)

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

local notation "L" => powerMonomialLiftData e hq he

private def simpleWeylColumns (i : Fin r) (j : Fin (r + 1)) : Fˣ :=
  if j = i.succ then -1 else 1

private theorem simpleWeyl_eq_rootWeylPowerLift (i : Fin r) :
    (L).simpleWeyl i =
      rootWeylPowerLift e hq i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne (-1) := rfl

include hc hk in
private theorem simpleWeyl_conj_rootWeylPowerLift (i : Fin r) {j k : Fin (r + 1)}
    (hjk : j ≠ k) (a : Fˣ) :
    (L).simpleWeyl i * rootWeylPowerLift e hq j k hjk a * ((L).simpleWeyl i)⁻¹ =
      rootWeylPowerLift e hq (simpleSwap i j) (simpleSwap i k) ((simpleSwap i).injective.ne hjk)
        (simpleWeylColumns i j / simpleWeylColumns i k * a) :=
  monomial_conj_rootWeylPowerLift e hq hc hk ((L).simpleWeyl i) (simpleSwap i) (simpleWeylColumns i)
    (by rw [(L).simpleWeyl_projects, toGL_simpleWeylMatrix]; rfl) j k hjk a

include hc hk in
/-- Weyl lifts on separated simple roots commute. -/
theorem powerSimpleWeyl_commute_of_separated {i j : Fin r} (hij : (i : ℕ) + 1 < j) :
    Commute ((L).simpleWeyl i) ((L).simpleWeyl j) := by
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hm : i.succ < j.castSucc := hij
  have hj : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have h₁ : simpleSwap i j.castSucc = j.castSucc :=
    Equiv.swap_apply_of_ne_of_ne (hi.trans hm).ne.symm hm.ne.symm
  have h₂ : simpleSwap i j.succ = j.succ :=
    Equiv.swap_apply_of_ne_of_ne (hi.trans (hm.trans hj)).ne.symm (hm.trans hj).ne.symm
  have hd : simpleWeylColumns (F := F) i j.castSucc / simpleWeylColumns i j.succ * (-1) = -1 := by
    simp [simpleWeylColumns, hm.ne.symm, (hm.trans hj).ne.symm]
  let a := (L).simpleWeyl i
  let b := (L).simpleWeyl j
  have hconj : a * b * a⁻¹ = b := by
    simpa only [h₁, h₂, hd, a, b, simpleWeyl_eq_rootWeylPowerLift] using
      simpleWeyl_conj_rootWeylPowerLift e hq he hc hk i (j := j.castSucc) (k := j.succ) hj.ne (-1)
  change a * b = b * a
  calc
    _ = (a * b * a⁻¹) * a := by group
    _ = _ := by rw [hconj]

include hc hk in
/-- The neighboring simple lifts satisfy the length-three braid. -/
theorem powerSimpleWeyl_braid_of_adjacent {i j : Fin r} (hij : (i : ℕ) + 1 = j) :
    (L).simpleWeyl i * (L).simpleWeyl j * (L).simpleWeyl i =
      (L).simpleWeyl j * (L).simpleWeyl i * (L).simpleWeyl j := by
  have hcj : i.succ = j.castSucc := Fin.ext hij
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hj : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have hm : i.succ < j.succ := hcj ▸ hj
  have h₁ : simpleSwap i j.castSucc = i.castSucc := by
    rw [← hcj, simpleSwap, Equiv.swap_apply_right]
  have h₂ : simpleSwap i j.succ = j.succ :=
    Equiv.swap_apply_of_ne_of_ne (hi.trans hm).ne.symm hm.ne.symm
  have h₃ : simpleSwap j i.castSucc = i.castSucc := by
    apply Equiv.swap_apply_of_ne_of_ne (b := j.succ) _ (hi.trans hm).ne
    rw [← hcj]
    exact hi.ne
  have h₄ : simpleSwap j j.succ = i.succ := by
    rw [hcj, simpleSwap, Equiv.swap_apply_right]
  have hd₁ : simpleWeylColumns (F := F) i j.castSucc / simpleWeylColumns i j.succ * (-1) = 1 := by
    simp [simpleWeylColumns, ← hcj, hm.ne.symm]
  have hd₂ : simpleWeylColumns (F := F) j i.castSucc / simpleWeylColumns j j.succ * 1 = -1 := by
    simp [simpleWeylColumns, (hi.trans hm).ne]
  let a := (L).simpleWeyl i
  let b := (L).simpleWeyl j
  let z := rootWeylPowerLift e hq i.castSucc j.succ (hi.trans hm).ne 1
  have hA : a * b * a⁻¹ = z := by
    simpa only [h₁, h₂, hd₁, a, b, z, simpleWeyl_eq_rootWeylPowerLift] using
      simpleWeyl_conj_rootWeylPowerLift e hq he hc hk i (j := j.castSucc) (k := j.succ) hj.ne (-1)
  have hB : b * z * b⁻¹ = a := by
    simpa only [h₃, h₄, hd₂, a, b, z, simpleWeyl_eq_rootWeylPowerLift] using
      simpleWeyl_conj_rootWeylPowerLift e hq he hc hk j (j := i.castSucc) (k := j.succ) (hi.trans hm).ne 1
  change a * b * a = b * a * b
  calc
    _ = (b * z * b⁻¹) * b * a := by rw [hB]
    _ = b * (z * a) := by group
    _ = _ := by rw [← hA]; group

include hc hk in
/-- The canonical Weyl lifts satisfy the type A braid relations. -/
theorem powerSimpleWeyl_satisfiesBraidRelations :
    Langlands.Group.SatisfiesBraidRelations simpleSwap (L).simpleWeyl :=
  satisfiesBraidRelations_simpleSwap (L).simpleWeyl
    (fun _ _ h => powerSimpleWeyl_commute_of_separated e hq he hc hk h)
    (fun _ _ h => powerSimpleWeyl_braid_of_adjacent e hq he hc hk h)

/-- Canonical unipotent and monomial lifts give Bruhat lift data for the finite-exponent
special-linear central extension. -/
noncomputable def powerBruhatLiftData : BruhatLiftData q :=
  BruhatLiftData.ofSurjectiveCentralKernel hq e he hc hk (L).monomialLift
    (L).monomialLift_projects (L).monomialLift_one

end Langlands.KazhdanPatterson
