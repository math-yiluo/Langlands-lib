import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Covering.KazhdanPatterson.TorusWeylTwist
import Langlands.Group.GL.UpperBruhatCells
import Langlands.GroupTheory.NilpotentPowerSection
import Mathlib.Data.Nat.Choose.Basic

/-! # Weyl transport of genuine root power characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap inl)

attribute [local instance] trivialCoefficientAction

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

private theorem rootDiagonal_swap (i j : Fin r) :
    kpRootDiagonal (F := F) j i = (kpRootDiagonal i j)⁻¹ := by
  ext x : 1
  simp only [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_rev, inv_inv]

private theorem torusPairing_mulSingle (i : Fin r) (a b : Fˣ) :
    torusPairing H c (Pi.mulSingle i a) (Pi.mulSingle i b) = H a b ^ c := by
  classical
  rw [torusPairing_apply, Fintype.prod_pi_mulSingle', Fintype.prod_pi_mulSingle']
  have hprod : (∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2),
      H ((Pi.mulSingle i a : Fin r → Fˣ) p.1) ((Pi.mulSingle i b : Fin r → Fˣ) p.2)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    by_cases h : p.1 = i
    · have h' : p.2 ≠ i := fun hi => hlt.ne (h.trans hi.symm)
      rw [Pi.mulSingle_eq_of_ne h', map_one]
    · rw [Pi.mulSingle_eq_of_ne h, map_one, MonoidHom.one_apply]
  rw [hprod, one_mul]

private abbrev singleMatrix (i : Fin r) : Fˣ →* GeneralLinear r F :=
  diagonalUnits.comp (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) i)

include hσ in
private theorem section_pow_single (i : Fin r) (x : Fˣ) (k : ℕ) :
    sectionMap σ (singleMatrix i x) ^ k = inl σ ((H x x ^ c) ^ k.choose 2) *
      sectionMap σ (singleMatrix i (x ^ k)) := by
  have hr (m : ℕ) : (sectionMap σ (singleMatrix i x) ^ m).right = singleMatrix i (x ^ m) := by
    change projection σ (sectionMap σ (singleMatrix i x) ^ m) = _
    rw [map_pow, projection_sectionMap, map_pow]
  have hl (m : ℕ) : (sectionMap σ (singleMatrix i x) ^ m).left = (H x x ^ c) ^ m.choose 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpow : ((H x x) ^ m) ^ c = ((H x x) ^ c) ^ m := by
        simpa only [zpow_natCast] using zpow_comm (H x x) (m : ℤ) c
      rw [pow_succ (sectionMap σ _), NormalizedTwoCocycle.Extension.mul_left, ih, hr,
        NormalizedTwoCocycle.Extension.sectionMap_left, NormalizedTwoCocycle.Extension.sectionMap_right,
        smul_one, mul_one]
      change _ * σ (diagonalUnits (Pi.mulSingle i (x ^ m)), diagonalUnits (Pi.mulSingle i x)) = _
      rw [hσ, torusPairing_mulSingle H c, show H (x ^ m) x = H x x ^ m from map_pow (H.flip x) x m,
        hpow, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_comm]
  apply NormalizedTwoCocycle.Extension.ext
  · rw [hl, NormalizedTwoCocycle.Extension.mul_left, NormalizedTwoCocycle.Extension.inl_left,
      NormalizedTwoCocycle.Extension.inl_right, NormalizedTwoCocycle.Extension.sectionMap_left,
      NormalizedTwoCocycle.Extension.sectionMap_right, smul_one, mul_one,
      NormalizedTwoCocycle.one_left, mul_one]
  · change projection σ (sectionMap σ (singleMatrix i x) ^ k) =
      projection σ (inl σ ((H x x ^ c) ^ k.choose 2) * sectionMap σ (singleMatrix i (x ^ k)))
    rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl, projection_sectionMap, one_mul]
    exact hr k

/-- The diagonal-coordinate pullback of a Weyl permutation. -/
def kpDiagonalWeylPullback (w : Equiv.Perm (Fin r)) : (Fin r → Fˣ) →* (Fin r → Fˣ) :=
  MonoidHom.pi (fun i => Pi.evalMonoidHom _ (w i))

@[simp]
theorem kpDiagonalWeylPullback_apply (w : Equiv.Perm (Fin r)) (t : Fin r → Fˣ) (i : Fin r) :
    kpDiagonalWeylPullback w t i = t (w i) := rfl

private theorem pullback_mulSingle (w : Equiv.Perm (Fin r)) (i : Fin r) (x : Fˣ) :
    kpDiagonalWeylPullback w (Pi.mulSingle i x) = Pi.mulSingle (w.symm i) x := by
  funext k
  have hi : w k = i ↔ k = w.symm i := by
    constructor
    · intro h
      rw [← h, w.symm_apply_apply]
    · rintro rfl
      exact w.apply_symm_apply i
  simp only [kpDiagonalWeylPullback_apply, Pi.mulSingle_apply, hi]

private theorem permutation_inv_conj_singleMatrix (w : Equiv.Perm (Fin r)) (i : Fin r) (x : Fˣ) :
    (permutation r F w)⁻¹ * singleMatrix i x * permutation r F w = singleMatrix (w.symm i) x := by
  change (permutation r F w)⁻¹ * diagonalUnits (Pi.mulSingle i x) * permutation r F w = _
  rw [GeneralLinear.permutation_inv, GeneralLinear.permutation_mul_diagonalUnits,
    ← GeneralLinear.permutation_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hfun : (fun k => (Pi.mulSingle i x : Fin r → Fˣ) (w⁻¹⁻¹ k)) = Pi.mulSingle (w.symm i) x := by
    rw [inv_inv]
    exact pullback_mulSingle w i x
  exact congrArg diagonalUnits hfun

include hA hσ in
private theorem conj_section_single_pow {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F w) (i : Fin r) (x : Fˣ) :
    g⁻¹ * sectionMap σ (singleMatrix i (x ^ n)) * g =
      sectionMap σ (singleMatrix (w.symm i) (x ^ n)) := by
  have hp : projection σ (g⁻¹ * sectionMap σ (singleMatrix i x) * g) =
      projection σ (sectionMap σ (singleMatrix (w.symm i) x)) := by
    rw [map_mul, map_mul, map_inv, projection_sectionMap, projection_sectionMap, hg]
    exact permutation_inv_conj_singleMatrix w i x
  have he := pow_eq_of_map_eq_of_central_kernel n (projection σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) hp
  have hconj (y : σ.Extension) (k : ℕ) : (g⁻¹ * y * g) ^ k = g⁻¹ * y ^ k * g := by
    have h := conj_pow (i := k) (a := g⁻¹) (b := y)
    rwa [inv_inv] at h
  have hcenter (a : A) : g⁻¹ * inl σ a * g = inl σ a := by
    have h := NormalizedTwoCocycle.Extension.conjugate_inl σ g⁻¹ a
    rw [inv_inv] at h
    exact h
  have hmove (a : A) (S : σ.Extension) : g⁻¹ * (inl σ a * S) * g = inl σ a * (g⁻¹ * S * g) := by
    calc g⁻¹ * (inl σ a * S) * g = (g⁻¹ * inl σ a * g) * (g⁻¹ * S * g) := by group
      _ = inl σ a * (g⁻¹ * S * g) := by rw [hcenter]
  rw [hconj, section_pow_single σ H c hσ, section_pow_single σ H c hσ, hmove] at he
  exact mul_left_cancel he

/-- The central power section commutes with Weyl pullback. -/
theorem kpTorusPowerSection_weyl {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F w) :
    (Subgroup.centerCongr (torusPermutationConj σ hg)).toMonoidHom.comp
        (kpTorusPowerSection σ H c n hA hσ) =
      (kpTorusPowerSection σ H c n hA hσ).comp (kpDiagonalWeylPullback w) := by
  let _ : CommMonoid (Subgroup.center (leviPreimage (BlockShape.singletons r) σ)) :=
    { (inferInstance : Monoid (Subgroup.center (leviPreimage (BlockShape.singletons r) σ))) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp a.2 b).symm }
  refine MonoidHom.functions_ext (Subgroup.center (leviPreimage (BlockShape.singletons r) σ))
    _ _ fun i x => ?_
  apply Subtype.ext
  apply Subtype.ext
  change g⁻¹ * sectionMap σ (diagonalUnits ((Pi.mulSingle i x : Fin r → Fˣ) ^ n)) * g =
    sectionMap σ (diagonalUnits (kpDiagonalWeylPullback w (Pi.mulSingle i x) ^ n))
  rw [pullback_mulSingle]
  rw [← Pi.mulSingle_pow, ← Pi.mulSingle_pow]
  exact conj_section_single_pow σ H c n hA hσ hg i x

/-- Weyl transport of a root power character uses the inverse permutation on
    both coroot positions. -/
theorem kpRootPowerCharacter_weylTwist {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = permutation r F w)
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ) (i j : Fin r) :
    kpRootPowerCharacter σ H c n hA hσ (kpWeylTwist σ hg ω) i j =
      kpRootPowerCharacter σ H c n hA hσ ω (w.symm i) (w.symm j) := by
  have h (x : Fˣ) : kpDiagonalWeylPullback w (kpRootDiagonal i j x) =
      kpRootDiagonal (w.symm i) (w.symm j) x := by
    change kpDiagonalWeylPullback w (Pi.mulSingle i x * (Pi.mulSingle j x)⁻¹) = _
    rw [map_mul, map_inv, pullback_mulSingle, pullback_mulSingle]
    rfl
  apply MonoidHom.ext
  intro x
  apply congrArg ω
  change ((Subgroup.centerCongr (torusPermutationConj σ hg)).toMonoidHom.comp
    (kpTorusPowerSection σ H c n hA hσ)) (kpRootDiagonal i j x) =
      kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal (w.symm i) (w.symm j) x)
  rw [kpTorusPowerSection_weyl σ H c n hA hσ hg, MonoidHom.comp_apply, h]

/-- Opposed coroots give inverse root characters. -/
theorem kpRootPowerCharacter_swap
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ) (i j : Fin r) :
    kpRootPowerCharacter σ H c n hA hσ ω j i =
      (kpRootPowerCharacter σ H c n hA hσ ω i j)⁻¹ := by
  apply MonoidHom.ext
  intro x
  let f := ω.comp (kpTorusPowerSection σ H c n hA hσ)
  change f (kpRootDiagonal j i x) = (f (kpRootDiagonal i j x))⁻¹
  rw [rootDiagonal_swap, MonoidHom.inv_apply, map_inv]

/-- Root characters multiply along consecutive coroot differences. -/
theorem kpRootPowerCharacter_mul
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ) (i j k : Fin r) :
    kpRootPowerCharacter σ H c n hA hσ ω i j * kpRootPowerCharacter σ H c n hA hσ ω j k =
      kpRootPowerCharacter σ H c n hA hσ ω i k := by
  have h : kpRootDiagonal (F := F) i j * kpRootDiagonal j k = kpRootDiagonal i k := by
    ext x : 1
    simp only [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply]
    rw [mul_assoc, inv_mul_cancel_left]
  apply MonoidHom.ext
  intro x
  let f := ω.comp (kpTorusPowerSection σ H c n hA hσ)
  change f (kpRootDiagonal i j x) * f (kpRootDiagonal j k x) = f (kpRootDiagonal i k x)
  rw [← map_mul, ← MonoidHom.mul_apply, h]

section Exceptional

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {q : ℕ} (σ' : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity q F))
  (H' : Fˣ →* Fˣ →* rootsOfUnity q F) (c' : ℤ) (hA' : ∀ a : rootsOfUnity q F, a ^ q = 1)
  (hσ' : ∀ t u : Fin r → Fˣ, σ' (diagonalUnits t, diagonalUnits u) = torusPairing H' c' t u)
  (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ') →* ℂˣ)
  (hω : IsKPExceptionalCharacter σ' H' c' hA' hσ' ω)

include hω in
/-- An exceptional root character is the residue-normalized absolute value to
    the signed difference of the two diagonal positions. -/
theorem kpRootPowerCharacter_exceptional (i j : Fin r) :
    kpRootPowerCharacter σ' H' c' q hA' hσ' ω i j =
      kpAbsoluteValueCharacter F ^ ((j.val : ℤ) - i.val) := by
  let χ := kpRootPowerCharacter σ' H' c' q hA' hσ' ω
  have hstep (i j : Fin r) (d : ℕ) (h : j.val = i.val + d) : χ i j = kpAbsoluteValueCharacter F ^ d := by
    induction d generalizing j with
    | zero =>
      have he : j = i := Fin.ext (by simpa using h)
      subst j
      refine MonoidHom.ext fun x => ?_
      simp only [χ, kpRootPowerCharacter, kpRootDiagonal, MonoidHom.comp_apply, MonoidHom.mul_apply,
        MonoidHom.inv_apply, mul_inv_cancel, map_one, MonoidHom.pow_apply, pow_zero]
    | succ d ih =>
      let k : Fin r := ⟨i.val + d, by omega⟩
      have hkj : k.val + 1 = j.val := by simpa [k, Nat.add_assoc] using h.symm
      calc
        χ i j = χ i k * χ k j := (kpRootPowerCharacter_mul σ' H' c' q hA' hσ' ω i k j).symm
        _ = _ := by
          rw [ih k rfl, show χ k j = kpAbsoluteValueCharacter F from hω k j hkj]
          refine MonoidHom.ext fun x => ?_
          simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, pow_succ]
  by_cases h : i.val ≤ j.val
  · have hij : j.val = i.val + (j.val - i.val) := by omega
    change χ i j = _
    rw [hstep i j _ hij, show ((j.val : ℤ) - i.val) = ((j.val - i.val : ℕ) : ℤ) by omega]
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.pow_apply, MonoidHom.zpow_apply, zpow_natCast]
  · have hji : i.val = j.val + (i.val - j.val) := by omega
    rw [kpRootPowerCharacter_swap σ' H' c' q hA' hσ' ω j i]
    change (χ j i)⁻¹ = _
    rw [hstep j i _ hji, show ((j.val : ℤ) - i.val) = -((i.val - j.val : ℕ) : ℤ) by omega]
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.inv_apply, MonoidHom.pow_apply, MonoidHom.zpow_apply, zpow_neg,
      zpow_natCast]

end Exceptional

end Langlands.KazhdanPatterson
