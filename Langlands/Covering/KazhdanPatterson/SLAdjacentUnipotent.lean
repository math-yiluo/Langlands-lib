import Langlands.Covering.KazhdanPatterson.UnipotentLifts
import Langlands.Covering.KazhdanPatterson.CorootCoordinates
import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Langlands.Group.GL.PermutationConjugateUnipotent

/-! # Upper-unipotent coordinates at a simple reflection -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear (permutation monomialRepresentative upperUnipotent)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)

universe u

variable {F : Type u} [Field F] {m r : ℕ}

/-- The upper transvection as an element of the special-linear upper unipotent. -/
def upperSLTransvection {i j : Fin m} (h : i < j) (t : F) : slUpperUnipotent m F :=
  ⟨transvection h.ne t, by
    change toGL (transvection h.ne t) ∈ upperUnipotent m F
    constructor
    · intro a b hba
      change Matrix.transvection i j t a b = 0
      have hab : a ≠ b := hba.ne.symm
      have hijab : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl, rfl⟩
        exact (not_lt_of_ge h.le) hba
      simp [Matrix.transvection, Matrix.one_apply_ne hab, hijab]
    · intro a
      change Matrix.transvection i j t a a = 1
      have hia : ¬ (i = a ∧ j = a) := fun hia => h.ne (hia.1.trans hia.2.symm)
      simp [Matrix.transvection, hia]⟩

@[simp]
theorem upperSLTransvection_adjacentEntry (i : Fin r) (s : F) :
    toGL (upperSLTransvection (Fin.castSucc_lt_succ (i := i)) s).val i.castSucc i.succ = s := by
  change Matrix.transvection i.castSucc i.succ s i.castSucc i.succ = s
  simp [Matrix.transvection, (Fin.castSucc_lt_succ (i := i)).ne]

private theorem diagonal_conj_upperUnipotent (d : Fin m → Fˣ) {v : GeneralLinear m F}
    (hv : v ∈ upperUnipotent m F) :
    (diagonalUnits d)⁻¹ * v * diagonalUnits d ∈ upperUnipotent m F := by
  rw [← map_inv]
  constructor
  · intro j k hkj
    change (diagonalUnits d⁻¹ * v * diagonalUnits d) j k = 0
    rw [diagonalUnits_mul_mul_apply, hv.1 hkj, mul_zero, zero_mul]
  · intro j
    rw [diagonalUnits_mul_mul_apply, hv.2 j, mul_one, Pi.inv_apply, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]

/-- A determinant-one diagonal normalizes the special-linear upper unipotent. -/
theorem diagonal_inv_conj_mem_slUpperUnipotent (a : slDiagonalTorus r F)
    (u : slUpperUnipotent (r + 1) F) : a.val⁻¹ * u.val * a.val ∈ slUpperUnipotent (r + 1) F := by
  obtain ⟨d, hd⟩ := a.property
  change toGL (a.val⁻¹ * u.val * a.val) ∈ upperUnipotent (r + 1) F
  have hd' : toGL (slDiagonalMatrix r F d) = diagonalUnits d.val := Units.ext rfl
  have h : toGL a.val = diagonalUnits d.val := (congrArg toGL hd).symm.trans hd'
  rw [map_mul, map_mul, map_inv, h]
  exact diagonal_conj_upperUnipotent d.val u.property

private theorem simpleSwap_preserves_lower_or_adjacent (i : Fin r) {j k : Fin (r + 1)}
    (h : k < j) : simpleSwap i k < simpleSwap i j ∨ j = i.succ ∧ k = i.castSucc := by
  let a := i.castSucc
  let b := i.succ
  have hab : a < b := Fin.castSucc_lt_succ
  change (Equiv.swap a b) k < (Equiv.swap a b) j ∨ j = b ∧ k = a
  by_cases hja : j = a
  · subst j
    have hka := h.ne
    have hkb := (h.trans hab).ne
    left
    rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_left]
    exact h.trans hab
  · by_cases hjb : j = b
    · subst j
      by_cases hka : k = a
      · exact Or.inr ⟨rfl, hka⟩
      · have hk' : k.val ≠ i.val := fun he => hka (Fin.ext he)
        have hk'' : k.val < i.val + 1 := h
        left
        rw [Equiv.swap_apply_of_ne_of_ne hka h.ne, Equiv.swap_apply_right]
        change k.val < i.val
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
      left
      by_cases hka : k = a
      · subst k
        have hj' : j.val ≠ i.val + 1 := fun he => hjb (Fin.ext he)
        have hj'' : i.val < j.val := h
        rw [Equiv.swap_apply_left]
        change i.val + 1 < j.val
        omega
      · by_cases hkb : k = b
        · subst k
          rw [Equiv.swap_apply_right]
          exact hab.trans h
        · rwa [Equiv.swap_apply_of_ne_of_ne hka hkb]

/-- A simple Weyl matrix conjugates an upper-unipotent with zero adjacent coordinate back
into the upper unipotent. -/
theorem simpleWeyl_inv_conj_mem_slUpperUnipotent (i : Fin r)
    (u : slUpperUnipotent (r + 1) F) (hu : toGL u.val i.castSucc i.succ = 0) :
    (simpleWeylMatrix i)⁻¹ * u.val * simpleWeylMatrix i ∈ slUpperUnipotent (r + 1) F := by
  let w := simpleSwap i
  let d : Fin (r + 1) → Fˣ := fun j => if j = i.succ then -1 else 1
  let p := permutation (r + 1) F w
  let g := toGL u.val
  have h : toGL (simpleWeylMatrix (F := F) i) = p * diagonalUnits d := toGL_simpleWeylMatrix i
  have hg : g ∈ upperUnipotent (r + 1) F := u.property
  have hperm : p⁻¹ * g * p ∈ upperUnipotent (r + 1) F := by
    apply GeneralLinear.permutation_inv_conj_mem_upperUnipotent hg
    intro j k hkj
    change (p⁻¹ * g * p) j k = 0
    rw [GeneralLinear.permutation_inv_conj_entry]
    obtain hk | ⟨rfl, rfl⟩ := simpleSwap_preserves_lower_or_adjacent i hkj
    · exact hg.1 hk
    · change toGL u.val (Equiv.swap i.castSucc i.succ i.succ)
        (Equiv.swap i.castSucc i.succ i.castSucc) = 0
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hu
  change toGL ((simpleWeylMatrix i)⁻¹ * u.val * simpleWeylMatrix i) ∈ upperUnipotent (r + 1) F
  rw [map_mul, map_mul, map_inv, h]
  have heq : (p * diagonalUnits d)⁻¹ * g * (p * diagonalUnits d) =
      (diagonalUnits d)⁻¹ * (p⁻¹ * g * p) * diagonalUnits d := by group
  rw [heq]
  exact diagonal_conj_upperUnipotent d hperm

/-- Pull out the root factor in the adjacent coordinate on the left. The remaining
factor can be moved to the right of the corresponding simple Weyl matrix. -/
theorem slUpperUnipotent_adjacent_factor (i : Fin r) (u : slUpperUnipotent (r + 1) F) :
    ∃ (s : F) (v w : slUpperUnipotent (r + 1) F),
      u = upperSLTransvection (Fin.castSucc_lt_succ (i := i)) s * v ∧
      v.val * simpleWeylMatrix i = simpleWeylMatrix i * w.val := by
  let s := toGL u.val i.castSucc i.succ
  let x := upperSLTransvection (Fin.castSucc_lt_succ (i := i)) s
  let v := x⁻¹ * u
  let e : slUpperUnipotent (r + 1) F ≃* upperUnipotent (r + 1) F := slUpperUnipotentEquiv
  let a := (GeneralLinear.UpperUnipotent.adjacentEntry (R := F) i).comp e.toMonoidHom
  have hx : a x = a u := congrArg Multiplicative.ofAdd (upperSLTransvection_adjacentEntry i s)
  have hv : a v = 1 := by
    change a (x⁻¹ * u) = 1
    rw [map_mul, map_inv, hx, inv_mul_cancel]
  have hv' : toGL v.val i.castSucc i.succ = 0 := congrArg Multiplicative.toAdd hv
  let w : slUpperUnipotent (r + 1) F :=
    ⟨_, simpleWeyl_inv_conj_mem_slUpperUnipotent i v hv'⟩
  refine ⟨s, v, w, ?_, ?_⟩
  · change u = x * (x⁻¹ * u)
    group
  · change _ = simpleWeylMatrix i * ((simpleWeylMatrix i)⁻¹ * v.val * simpleWeylMatrix i)
    group

end Langlands.KazhdanPatterson
