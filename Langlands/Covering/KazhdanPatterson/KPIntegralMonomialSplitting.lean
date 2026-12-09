import Langlands.Covering.KazhdanPatterson.IntegralRootLifts
import Langlands.Covering.KazhdanPatterson.TameIntegralNormalization

/-! # Integral monomial lifts in an arbitrary splitting -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Matrix Matrix.SpecialLinearGroup ValuativeRel

variable {F W : Type*} [Field F] [ValuativeRel F] [Group W] {r : ℕ}
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

local notation "O" => Valuation.integer (valuation F)
local notation "V" => IwahoriLevel.V (tameIwahoriLevel F)

/-- On integral monomial matrices, every splitting of the integral special linear
subgroup agrees with the normalized Bruhat section if the covering degree is a unit.
The normalized lift is built from integral transvections, whose lifts are forced by
the power formula. -/
theorem integralSplitting_eq_bruhatSection_of_monomial
    (s : integralSpecialLinear (r + 1) O →* W) (hs : ∀ u, q (s u) = u.val)
    (hei : (e : F)⁻¹ ∈ O) (u : integralSpecialLinear (r + 1) O)
    (hu : IsSpecialLinearMonomial u.val) :
    s u = (powerBruhatLiftData e hq he hc hk).sectionMap u.val := by
  let M := powerMonomialLiftData e hq he
  have hroot {i j : Fin (r + 1)} (hij : i ≠ j) {a : F} (ha : a ∈ O) :
      transvectionPowerLift e hq hij a ∈ s.range := by
    let b : O := ⟨(e : F)⁻¹ * a, (O).mul_mem hei ha⟩
    let v := integralTransvectionHom O hij (Multiplicative.ofAdd b)
    have hv : q (s v) = transvection hij ((e : F)⁻¹ * a) := hs v
    rw [transvectionPowerLift_eq_pow e hq hc hk hij a (s v) hv, ← map_pow]
    exact ⟨v ^ e, rfl⟩
  have hweyl {i j : Fin (r + 1)} (hij : i ≠ j) {a : Fˣ} (ha : a ∈ V) :
      rootWeylPowerLift e hq i j hij a ∈ s.range :=
    s.range.mul_mem (hroot hij ha.1)
      (s.range.mul_mem (hroot hij.symm ((O).neg_mem ha.2)) (hroot hij ha.1))
  have hneg : (-1 : Fˣ) ∈ V := by
    refine ⟨?_, ?_⟩ <;> simp
  have hw (w : Equiv.Perm (Fin (r + 1))) : M.weylLift w ∈ s.range := by
    unfold MonomialLiftData.weylLift
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact hweyl (Fin.castSucc_lt_succ (i := i)).ne hneg
  have hcoro (i : Fin r) {x : Fˣ} (hx : x ∈ V) : M.simpleCoroot i x ∈ s.range :=
    s.range.mul_mem (hweyl (Fin.castSucc_lt_succ (i := i)).ne hx)
      (s.range.inv_mem (hweyl (Fin.castSucc_lt_succ (i := i)).ne (Subgroup.one_mem _)))
  have ht (t : slDiagonalTorus r F) (ht : t.val ∈ slMonomialOn r V) :
      M.torusLift t ∈ s.range := by
    let x := (slDiagonalCorootEquiv r F).symm t
    change (List.ofFn fun i => M.correctedCorootLift i (x i)).reverse.prod ∈ _
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hy)
    have hx : x i ∈ V := slDiagonalCorootEquiv_symm_mem ht i
    have h₁ := hcoro i hx
    have h₂ := hcoro i (Subgroup.mul_mem _ hx hx)
    exact s.range.mul_mem h₁ (s.range.mul_mem (s.range.mul_mem h₁ h₁) (s.range.inv_mem h₂))
  let m := (⟨u.val, hu⟩ : {g : SpecialLinearGroup (Fin (r + 1)) F // IsSpecialLinearMonomial g})
  let p := slMonomialWeylEquiv.symm m
  have hp : u.val = p.1.val * weylMatrix p.2 := by
    have h := congrArg Subtype.val (slMonomialWeylEquiv.apply_symm_apply m)
    rw [slMonomialWeylEquiv_apply_val] at h
    exact h.symm
  have hW : weylMatrix p.2 ∈ integralSpecialLinear (r + 1) O := by
    obtain ⟨a, ha⟩ := hw p.2
    rw [← M.weylLift_projects, ← ha, hs]
    exact a.property
  have hpV : p.1.val ∈ slMonomialOn r V := by
    rw [show p.1.val = u.val * (weylMatrix p.2)⁻¹ by rw [hp, mul_inv_cancel_right]]
    exact mul_mem (mem_slMonomialOn_of_integral hu u.property)
      (inv_mem (mem_slMonomialOn_of_integral ⟨p.2, weylMatrix_monomial p.2⟩ hW))
  have hmem : (powerBruhatLiftData e hq he hc hk).sectionMap u.val ∈ s.range := by
    rw [BruhatLiftData.sectionMap_monomial (powerBruhatLiftData e hq he hc hk) m]
    change M.torusLift p.1 * M.weylLift p.2 ∈ _
    exact s.range.mul_mem (ht p.1 hpV) (hw p.2)
  obtain ⟨a, ha⟩ := hmem
  have ha' : a = u := Subtype.ext ((hs a).symm.trans ((congrArg q ha).trans
    ((powerBruhatLiftData e hq he hc hk).sectionMap.map_apply u.val)))
  exact ha' ▸ ha

end Langlands.KazhdanPatterson
