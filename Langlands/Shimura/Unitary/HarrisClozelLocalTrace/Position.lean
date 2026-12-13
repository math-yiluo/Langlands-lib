import Langlands.Group.GL.CartanProof
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Tuple.Sort
import Langlands.Group.GL.UpperBruhatProof
import Langlands.Group.GL.UpperTriangularCartan
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Congruence

/-!
# Relative position and the energy of a Cartan vector
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Finset
variable {ι : Type*} [Fintype ι]

def energy (a : ι → ℤ) := ∑ i, ∑ j, (a i - a j)^2

def step (b : ι → ℤ) (s : ℤ) (i : ι) : ℤ := if s ≤ b i then 1 else 0

omit [Fintype ι] in
private theorem step_gap {L H : ℤ} {b : ι → ℤ} (hL : ∀ i, L ≤ b i) (hH : ∀ i, b i ≤ H)
    (i j : ι) (hij : b j ≤ b i) (a : ι → ℤ) :
    ∑ s ∈ Ioc L H, (((a + step b s) i - (a + step b s) j)^2 - (a i - a j)^2) =
      ((a + b) i - (a + b) j)^2 - (a i - a j)^2 - ((b i - b j)^2 - |b i - b j|) := by
  have sub : Ioc (b j) (b i) ⊆ Ioc L H := Ioc_subset_Ioc (hL j) (hH i)
  rw [← sum_subset sub (by
    intro s _ hs
    simp only [mem_Ioc] at hs
    simp only [Pi.add_apply, step]
    split_ifs <;> first | ring1 | omega)]
  have he (s : ℤ) (hs : s ∈ Ioc (b j) (b i)) :
      ((a + step b s) i - (a + step b s) j)^2 - (a i - a j)^2 = 2 * (a i - a j) + 1 := by
    rw [mem_Ioc] at hs
    simp only [Pi.add_apply, step, ite_eq_left hs.2, ite_eq_right (not_le.mpr hs.1)]
    ring
  rw [sum_congr rfl he, sum_const, Int.card_Ioc, nsmul_eq_mul, Int.toNat_sub_of_le hij,
    abs_of_nonneg (sub_nonneg.mpr hij)]
  simp only [Pi.add_apply]
  ring

omit [Fintype ι] in
private theorem step_gap_any {L H : ℤ} {b : ι → ℤ} (hL : ∀ i, L ≤ b i) (hH : ∀ i, b i ≤ H)
    (i j : ι) (a : ι → ℤ) :
    ∑ s ∈ Ioc L H, (((a + step b s) i - (a + step b s) j)^2 - (a i - a j)^2) =
      ((a + b) i - (a + b) j)^2 - (a i - a j)^2 - ((b i - b j)^2 - |b i - b j|) := by
  rcases le_total (b j) (b i) with h | h
  · exact step_gap hL hH i j h a
  simpa only [sub_sq_comm ((a + step b _) j) ((a + step b _) i), sub_sq_comm (a j) (a i),
    sub_sq_comm ((a + b) j) ((a + b) i), sub_sq_comm (b j) (b i), abs_sub_comm (b j) (b i)]
    using step_gap hL hH j i h a

theorem energy_decomposition {L H : ℤ} {b : ι → ℤ} (hL : ∀ i, L ≤ b i) (hH : ∀ i, b i ≤ H)
    (a : ι → ℤ) :
    ∑ s ∈ Ioc L H, (energy (a + step b s) - energy a) =
      energy (a+b) - energy a - ∑ i, ∑ j, ((b i - b j)^2 - |b i - b j|) := by
  simp only [energy, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => step_gap_any hL hH i j a

theorem energy_gap_bound {L H : ℤ} {a b : ι → ℤ} (hL : ∀ i, L ≤ b i) (hH : ∀ i, b i ≤ H)
    (h : ∀ s ∈ Ioc L H, energy a ≤ energy (a + step b s)) (i j : ι) :
    (b i - b j)^2 - |b i - b j| ≤ energy (a+b) - energy a := by
  have hn : ∀ i j, 0 ≤ (b i - b j)^2 - |b i - b j| := by
    intro k l
    rw [← sq_abs]
    rcases (show |b k - b l| = 0 ∨ 1 ≤ |b k - b l| by have := abs_nonneg (b k - b l); omega) with he | he
    · simp [he]
    · nlinarith
  have he := sum_nonneg (s := Ioc L H) fun s hs => sub_nonneg.mpr (h s hs)
  rw [energy_decomposition hL hH] at he
  refine le_trans ?_ (sub_nonneg.mp he)
  exact (single_le_sum (f := fun l => (b i - b l)^2 - |b i - b l|)
    (fun l _ => hn i l) (mem_univ j)).trans
    (single_le_sum (fun k _ => sum_nonneg (fun l _ => hn k l)) (mem_univ i))

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear.Cartan Finset
variable {n : ℕ}

theorem energy_eq (a : Fin n → ℤ) :
    energy a = 2 * n * (∑ i, (a i)^2) - 2 * (∑ i, a i)^2 := by
  simp only [energy, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

theorem energy_perm (a : Fin n → ℤ) (p : Equiv.Perm (Fin n)) :
    energy (a ∘ p) = energy a := by
  simp only [energy_eq, Function.comp_apply, Equiv.sum_comp p a, Equiv.sum_comp p (fun i => (a i)^2)]

private lemma sum_prod_nonneg (d : Fin n → ℤ) (hd : Antitone d) (u : ℕ → ℤ)
    (hu : ∀ i, u i ≤ 0) (h0 : u 0 = 0) (hn : u n = 0) :
    0 ≤ ∑ i : Fin n, d i * (u i - u (i.val+1)) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [mul_sub, sum_sub_distrib, sub_nonneg]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i : Fin (n+1) => d i * u i.val)]
    simp only [Fin.val_last, hn, Fin.val_zero, h0, mul_zero, add_zero, zero_add]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonpos_right (hd (Fin.castSucc_le_succ i)) (hu _)

theorem energy_le_of_tail {d c : Fin n → ℤ} (hd : Antitone d)
    (h : ∀ k, tailSum c k ≤ tailSum d k) (hs : ∑ i, c i = ∑ i, d i) : energy d ≤ energy c := by
  have he := sum_prod_nonneg d hd (fun k => tailSum c k - tailSum d k)
    (fun k => sub_nonpos.mpr (h k)) (by simp [tailSum, hs]) (by simp [tailSum, Nat.not_le.mpr (Fin.isLt _)])
  have he' : 0 ≤ ∑ i, d i * (c i - d i) := by
    convert he using 1
    apply sum_congr rfl
    intro i _
    conv_lhs => rhs; rw [apply_eq_tailSum_sub c i, apply_eq_tailSum_sub d i]
    ring
  rw [energy_eq, energy_eq, hs]
  refine sub_le_sub ?_ le_rfl
  have hl : ∑ i, 2 * (d i * (c i - d i)) ≤ ∑ i, ((c i)^2 - (d i)^2) := by
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (c i - d i)]
  rw [← mul_sum, sum_sub_distrib] at hl
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem energy_le_of_minors {d c : Fin n → ℤ}
    (h : ∀ k (f : Fin (n-k) → Fin n), Function.Injective f → tailSum c k ≤ ∑ i, d (f i))
    (hs : ∑ i, c i = ∑ i, d i) : energy d ≤ energy c := by
  let p := Tuple.sort (fun i => -d i)
  rw [← energy_perm d p]
  refine energy_le_of_tail ?_ ?_ (by simp only [Function.comp_apply, Equiv.sum_comp p d, hs])
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -d i) hij)
  · intro k
    rw [← sum_tailIndex (d ∘ p)]
    exact h k _ (p.injective.comp (tailIndex_injective n k))

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix IsLocalRing GeneralLinear GeneralLinear.Iwasawa ValuativeRel

variable {n : ℕ}

theorem map_permutation {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.map f (permutation n R w) = permutation n S w := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.map_apply, permutation_entry, permutation_entry]
  split <;> simp

section
variable {R : Type*} [CommRing R] [IsLocalRing R]

private theorem lift_upper (a : GeneralLinear n (ResidueField R))
    (ha : ∀ i j, j < i → a i j = 0) :
    ∃ b : GeneralLinear n R, GeneralLinearGroup.map (residue R) b = a ∧
      ∀ i j, j < i → b i j = 0 := by
  choose f hf using (residue_surjective (R := R))
  let M := Matrix.of fun i j => if j < i then 0 else f (a i j)
  have he : (residue R).mapMatrix M = a.val := by
    ext i j
    change residue R (if j < i then 0 else f (a i j)) = a i j
    split
    · rename_i h
      rw [ha i j h, map_zero]
    · exact hf _
  have hm : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, he]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit).ne_zero
  refine ⟨hm.unit, Units.ext he, ?_⟩
  intro i j hij
  change (if j < i then (0 : R) else f (a i j)) = 0
  exact ite_eq_left hij

private theorem factor (g : GeneralLinear n R) :
    ∃ (a b u : GeneralLinear n R) (w : Equiv.Perm (Fin n)),
      (∀ i j, j < i → a i j = 0) ∧ (∀ i j, j < i → b i j = 0) ∧
      GeneralLinearGroup.map (residue R) u = 1 ∧ g = a * permutation n R w * u * b := by
  obtain ⟨a,b,w,ha,hb,hg⟩ := fieldUpperBruhatFactorizationTheorem _ n
    (GeneralLinearGroup.map (residue R) g)
  obtain ⟨A,hA,hA'⟩ := lift_upper a ha
  obtain ⟨B,hB,hB'⟩ := lift_upper b hb
  refine ⟨A,B,(A * permutation n R w)⁻¹ * g * B⁻¹,w,hA',hB',?_,by group⟩
  rw [map_mul, map_mul, map_inv, map_mul, map_permutation, hA, hg, map_inv, hB]
  group

private theorem det_unit (u : GeneralLinear n R) (hu : GeneralLinearGroup.map (residue R) u = 1)
    {r : ℕ} (f : Fin r → Fin n) (hf : Function.Injective f) :
    IsUnit (u.val.submatrix f f).det := by
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
  change (((GeneralLinearGroup.map (residue R) u).val.submatrix f f)).det ≠ 0
  rw [hu, Units.val_one, Matrix.submatrix_one f hf, Matrix.det_one]
  exact one_ne_zero
end

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ} (hp : IsUniformizingElement (valuation F) π)

include hp in
private theorem lift_at (u : GeneralLinear n (valuation F).integer)
    (hu : GeneralLinearGroup.map (residue _) u = 1) :
    At (valuation F) π 1 (GeneralLinearGroup.map (valuation F).integer.subtype u) := by
  intro i j
  have he : u i j - (1 : GeneralLinear n (valuation F).integer) i j ∈ maximalIdeal _ := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← GeneralLinearGroup.map_apply,
      ← GeneralLinearGroup.map_apply, hu, map_one]
  have he' := (level_iff hp 1 ((u i j - (1 : GeneralLinear n (valuation F).integer) i j :
    (valuation F).integer) : F)).mp ⟨_, by rwa [pow_one], rfl⟩
  change valuation F ((valuation F).integer.subtype (_ - _)) ≤ _ at he'
  rw [map_sub, ← GeneralLinearGroup.map_apply, ← GeneralLinearGroup.map_apply, map_one] at he'
  exact he'

include hp in
theorem residual_factor {g : GeneralLinear n F} (hg : g ∈ integralRange (valuation F) n) :
    ∃ (a b u : GeneralLinear n F) (w : Equiv.Perm (Fin n)),
      a ∈ integralRange (valuation F) n ∧ b ∈ integralRange (valuation F) n ∧
      u ∈ integralRange (valuation F) n ∧
      (∀ i j, j < i → a i j = 0) ∧ (∀ i j, j < i → b i j = 0) ∧
      At (valuation F) π 1 u ∧
      (∀ (r : ℕ) (f : Fin r → Fin n), Function.Injective f →
        valuation F (u.val.submatrix f f).det = 1) ∧
      g = a * permutation n F w * u * b := by
  obtain ⟨G, rfl⟩ := hg
  obtain ⟨a,b,u,w,ha,hb,hu,h⟩ := factor G
  let L := GeneralLinearGroup.map (n := Fin n) (valuation F).integer.subtype
  refine ⟨L a,L b,L u,w,⟨a,rfl⟩,⟨b,rfl⟩,⟨u,rfl⟩,?_,?_,lift_at hp u hu,?_,?_⟩
  · intro i j hij
    rw [show (L a) i j = _ from GeneralLinearGroup.map_apply _ i j a, ha i j hij, map_zero]
  · intro i j hij
    rw [show (L b) i j = _ from GeneralLinearGroup.map_apply _ i j b, hb i j hij, map_zero]
  · intro r f hf
    change valuation F ((valuation F).integer.subtype.mapMatrix (u.val.submatrix f f)).det = 1
    rw [← RingHom.map_det]
    exact (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp
      (det_unit u hu f hf)
  · unfold L
    rw [h, map_mul, map_mul, map_mul, map_permutation]

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix GeneralLinear GeneralLinear.Iwasawa GeneralLinear.Cartan ValuativeRel

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ} (hp : IsUniformizingElement (valuation F) π)
  {n : ℕ}

abbrev integral (F : Type) [Field F] [ValuativeRel F] (n : ℕ) := integralRange (valuation F) n

section
omit [ValuativeRel F]
lemma tadd (a b : Fin n → ℤ) : torus π (a + b) = torus π a * torus π b := by
  rw [torus, torus, torus, ← map_mul]
  congr 1
  funext i
  simp [_root_.zpow_add]

lemma tneg (a : Fin n → ℤ) : torus π (-a) = (torus π a)⁻¹ := by
  rw [torus, torus, ← map_inv]
  congr 1
  funext i
  simp

lemma tzero : torus π (0 : Fin n → ℤ) = 1 := by
  rw [torus, ← map_one diagonalUnits]
  congr 1
  funext i
  simp

lemma tperm (a : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    torus π a * permutation n F w = permutation n F w * torus π (a ∘ w) := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [mul_permutation_entry, permutation_mul_entry, torus_val, torus_val,
    diagonal_apply, diagonal_apply]
  simp [Equiv.symm_apply_eq]

end

lemma perm_mem (w : Equiv.Perm (Fin n)) : permutation n F w ∈ integral F n :=
  ⟨permutation n (valuation F).integer w, map_permutation _ _⟩

/-- The antitone Cartan vector. -/
def coord (x : GeneralLinear n F) : Fin n → ℤ := (exists_cartan hp n x).choose

lemma coord_anti (x : GeneralLinear n F) : Antitone (coord hp x) :=
  (exists_cartan hp n x).choose_spec.1

lemma coord_spec (x : GeneralLinear n F) : ∃ k ∈ integral F n, ∃ l ∈ integral F n,
    x = k * torus π (coord hp x) * l := (exists_cartan hp n x).choose_spec.2

lemma coord_eq {x k l : GeneralLinear n F} {a : Fin n → ℤ}
    (ha : Antitone a) (hk : k ∈ integral F n) (hl : l ∈ integral F n)
    (hx : x = k * torus π a * l) : coord hp x = a := by
  obtain ⟨p,hp',q,hq,he⟩ := coord_spec hp x
  exact exponent_unique hp (coord_anti hp x) ha hp' hq hk hl (he.symm.trans hx)

lemma coord_invariant (x : GeneralLinear n F) {k l : GeneralLinear n F}
    (hk : k ∈ integral F n) (hl : l ∈ integral F n) :
    coord hp (k*x*l) = coord hp x := by
  obtain ⟨p,hp',q,hq,he⟩ := coord_spec hp x
  exact coord_eq hp (coord_anti hp x) (mul_mem hk hp') (mul_mem hq hl)
    (by
      conv_lhs => rw [he]
      simp only [mul_assoc])

lemma coord_left (x : GeneralLinear n F) {k : GeneralLinear n F} (hk : k ∈ integral F n) :
    coord hp (k*x) = coord hp x := by simpa using coord_invariant hp x hk (one_mem _)

lemma coord_right (x : GeneralLinear n F) {k : GeneralLinear n F} (hk : k ∈ integral F n) :
    coord hp (x*k) = coord hp x := by simpa using coord_invariant hp x (one_mem _) hk

lemma coord_torus (a : Fin n → ℤ) :
    ∃ w : Equiv.Perm (Fin n), coord hp (torus π a) = a ∘ w := by
  let w := Tuple.sort (fun i => -a i)
  refine ⟨w, coord_eq hp ?_ (perm_mem w) (inv_mem (perm_mem w)) ?_⟩
  · intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -a i) hij)
  rw [← tperm, mul_inv_cancel_right]

lemma coord_inv (x : GeneralLinear n F) :
    coord hp x⁻¹ = -(coord hp x ∘ Fin.revPerm) := by
  obtain ⟨p,hp',q,hq,he⟩ := coord_spec hp x
  refine coord_eq hp ?_ (mul_mem (inv_mem hq) (perm_mem Fin.revPerm))
    (mul_mem (inv_mem (perm_mem Fin.revPerm)) (inv_mem hp')) ?_
  · intro i j hij
    exact neg_le_neg (coord_anti hp x (Fin.rev_le_rev.mpr hij))
  change x⁻¹ = _ * torus π ((-coord hp x) ∘ Fin.revPerm) * _
  rw [mul_assoc _ (permutation n F Fin.revPerm), ← tperm, tneg]
  conv_lhs => rw [he]
  group

def height (x : GeneralLinear n F) := energy (coord hp x)

lemma height_torus (a : Fin n → ℤ) : height hp (torus π a) = energy a := by
  obtain ⟨w,hw⟩ := coord_torus hp a
  rw [height,hw,energy_perm]

lemma height_invariant (x : GeneralLinear n F) {k l : GeneralLinear n F}
    (hk : k ∈ integral F n) (hl : l ∈ integral F n) :
    height hp (k*x*l) = height hp x := congrArg energy (coord_invariant hp x hk hl)

lemma det_integral {k : GeneralLinear n F} (hk : k ∈ integral F n) :
    valuation F k.val.det = 1 := by
  obtain ⟨K,rfl⟩ := hk
  change valuation F ((valuation F).integer.subtype.mapMatrix K.val).det = 1
  rw [← RingHom.map_det]
  exact (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp K.isUnit)

lemma det_torus (a : Fin n → ℤ) :
    valuation F (torus π a).val.det = valuation F (π : F) ^ (∑ i, a i) := by
  rw [torus_val, det_diagonal, map_prod]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact prod_zpow_eq _ (valuation_pos _ π).ne' _

lemma det_coord (x : GeneralLinear n F) :
    valuation F x.val.det = valuation F (π : F) ^ (∑ i, coord hp x i) := by
  obtain ⟨p,hp',q,hq,he⟩ := coord_spec hp x
  conv_lhs => rw [he]
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, det_integral hp',
    det_integral hq, det_torus, one_mul, mul_one]

lemma minor_bound (x : GeneralLinear n F) (k : ℕ) (f g : Fin (n-k) → Fin n) :
    valuation F (x.val.submatrix f g).det ≤ valuation F (π : F) ^ tailSum (coord hp x) k := by
  obtain ⟨p,hp',q,hq,he⟩ := coord_spec hp x
  conv_lhs => rw [he]
  exact minor_mul_right_le (entry_mem_of_mem hq) (minor_mul_left_le (entry_mem_of_mem hp')
    (minor_torus_le hp.1 (coord_anti hp x) k)) f g

omit [ValuativeRel F] in
lemma minor_scale (a b : Fin n → ℤ) (u : GeneralLinear n F) {r : ℕ} (f : Fin r → Fin n) :
    ((torus π a * u * torus π b).val.submatrix f f) =
      (torus π (a ∘ f)).val * (u.val.submatrix f f) * (torus π (b ∘ f)).val := by
  ext i j
  simp only [Units.val_mul, torus_val, submatrix_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Function.comp_apply]

lemma height_lower (a b : Fin n → ℤ) {u : GeneralLinear n F}
    (hu : u ∈ integral F n)
    (hminor : ∀ (r : ℕ) (f : Fin r → Fin n), Function.Injective f →
        valuation F (u.val.submatrix f f).det = 1) :
    energy (a+b) ≤ height hp (torus π a * u * torus π b) := by
  have hz := valuation_pos (valuation F) π
  apply energy_le_of_minors
  · intro k f hf
    have hb := minor_bound hp (torus π a * u * torus π b) k f f
    rw [minor_scale, det_mul, det_mul, map_mul, map_mul, det_torus, det_torus,
      hminor _ f hf, mul_one, ← zpow_add₀ hz.ne'] at hb
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hz hp.1).mp hb
  · have hb := det_coord hp (torus π a * u * torus π b)
    conv_lhs at hb =>
      rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, det_torus,
        det_torus, det_integral hu, mul_one, ← zpow_add₀ hz.ne']
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact (zpow_right_strictAnti₀ hz hp.1).injective hb.symm

lemma integral_level_zero : integral F n = rankPrincipalLevel F n 0 := by
  cases n with
  | zero =>
    ext g
    rw [eq_one_of_rank_zero F g]
    simp
  | succ n =>
    rw [rankPrincipalLevel_succ, Conductor.principalLevelSubgroup_zero]
    rfl

include hp in
lemma absorb_upper {a : Fin n → ℤ} (ha : Antitone a) {u : GeneralLinear n F}
    (hu : u ∈ integral F n) (hu' : ∀ i j, j < i → u i j = 0) :
    torus π a * u * (torus π a)⁻¹ ∈ integral F n := by
  rw [integral_level_zero] at hu ⊢
  exact torus_conj_mem_rankPrincipalLevel_of_upperTriangular hp.1.le ha
    ((mem_upperTriangularSubgroup_iff u).mpr hu') hu

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open Matrix GeneralLinear GeneralLinear.Iwasawa ValuativeRel

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ} (hp : IsUniformizingElement (valuation F) π)
  {n : ℕ}

lemma step_bit (b : Fin n → ℤ) (s : ℤ) (i : Fin n) :
    step b s i = 0 ∨ step b s i = 1 := by unfold step; split <;> simp

lemma step_diff (b : Fin n → ℤ) (s : ℤ) (i j : Fin n) : step b s i ≤ step b s j + 1 := by
  have := step_bit b s i
  have := step_bit b s j
  omega

lemma integral_iff_level {x : GeneralLinear n F} :
    x ∈ integral F n ↔ Level (valuation F) π 0 x.val ∧ Level (valuation F) π 0 (x⁻¹).val := by
  refine ⟨fun h => ⟨level_zero_integral h,level_zero_integral (inv_mem h)⟩, ?_⟩
  rintro ⟨h,h'⟩
  cases n with
  | zero => rw [eq_one_of_rank_zero F x]; exact one_mem _
  | succ n =>
    rw [integral, integralRange_succ, Conductor.mem_integralSubgroup]
    simp only [Level, zpow_zero] at h h'
    exact ⟨fun i j => (Valuation.mem_integer_iff _ _).mpr (h i j),
      fun i j => (Valuation.mem_integer_iff _ _).mpr (h' i j)⟩

include hp in
lemma absorb_step {u : GeneralLinear n F} (hu : u ∈ integral F n)
    (hu' : At (valuation F) π 1 u) (b : Fin n → ℤ) (s : ℤ) :
    (torus π (step b s))⁻¹ * u * torus π (step b s) ∈ integral F n := by
  have he {t : GeneralLinear n F} (ht : At (valuation F) π 1 t) :
      Level (valuation F) π 0 ((torus π (step b s))⁻¹ * t * torus π (step b s)).val := by
    apply At.integral (r := 0) _ hp.1 le_rfl
    rw [at_torus]
    intro i j
    have := step_diff b s i j
    exact (ht i j).trans ((zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos _ π) hp.1).mpr
      (by omega))
  rw [integral_iff_level (π := π)]
  refine ⟨he hu', ?_⟩
  have hi := Level.mul (level_zero_integral (inv_mem hu)) hu'
  rw [zero_add, mul_sub, Units.inv_mul, mul_one] at hi
  have ht := Level.sub (A := (0 : Matrix (Fin n) (Fin n) F)) (by intro i j; simp) hi
  rw [zero_sub, neg_sub] at ht
  rw [show ((torus π (step b s))⁻¹ * u * torus π (step b s))⁻¹ =
    (torus π (step b s))⁻¹ * u⁻¹ * torus π (step b s) by group]
  exact he ht

/-- Relative position with the first point and the base point in a common chamber
at the level of reduction modulo the maximal ideal. -/
theorem relative_position (x y : GeneralLinear n F) :
    let b := -coord hp (y⁻¹*x)
    ∃ (a : Fin n → ℤ) (k l : GeneralLinear n F), k ∈ integral F n ∧ l ∈ integral F n ∧
      y = x*k*torus π b*l ∧ height hp x = energy a ∧ energy (a+b) ≤ height hp y ∧
      ∀ s, height hp (x*k*torus π (step b s)) = energy (a + step b s) := by
  intro b
  let d := coord hp x
  obtain ⟨p,hp',q,hq,hx⟩ := coord_spec hp x
  obtain ⟨r,hr,t,ht,hxy⟩ := coord_spec hp (y⁻¹*x)
  obtain ⟨A,B,u,w,hA,hB,hu,hA',hB',hu',hm,h⟩ := residual_factor hp (mul_mem hq (inv_mem ht))
  let k := t⁻¹ * B⁻¹
  let l := (torus π (coord hp (y⁻¹*x)) * B * (torus π (coord hp (y⁻¹*x)))⁻¹) * r⁻¹
  let a := d ∘ w
  let P := p * (torus π d * A * (torus π d)⁻¹) * permutation n F w
  have hP : P ∈ integral F n :=
    mul_mem (mul_mem hp' (absorb_upper hp (coord_anti hp x) hA hA')) (perm_mem w)
  have hl : l ∈ integral F n :=
    mul_mem (absorb_upper hp (coord_anti hp _) hB hB') (inv_mem hr)
  have he : x*k = P * (torus π a * u) := by
    change x = p * torus π d * q at hx
    unfold k P a
    rw [hx, ← mul_assoc, mul_assoc (p * torus π d) q, h]
    rw [mul_assoc (p * _) (permutation n F w), ← mul_assoc (permutation n F w), ← tperm]
    group
  have hy : y = x*k*torus π b*l := by
    unfold k b l
    rw [tneg]
    have he' : x = y * (r * torus π (coord hp (y⁻¹*x)) * t) := by
      rw [← hxy, mul_inv_cancel_left]
    calc y = (y * (r * torus π (coord hp (y⁻¹*x)) * t)) * (t⁻¹ * B⁻¹) *
        (torus π (coord hp (y⁻¹*x)))⁻¹ *
        (torus π (coord hp (y⁻¹*x)) * B * (torus π (coord hp (y⁻¹*x)))⁻¹ * r⁻¹) := by group
      _ = _ := by rw [← he']
  refine ⟨a,k,l,mul_mem (inv_mem ht) (inv_mem hB),hl,hy,(energy_perm d w).symm,?_,?_⟩
  · rw [hy, he, mul_assoc P, height_invariant hp _ hP hl]
    exact height_lower hp a b hu hm
  · intro s
    have hs := absorb_step hp hu hu' b s
    rw [he, show P * (torus π a * u) * torus π (step b s) =
      P * torus π (a + step b s) * ((torus π (step b s))⁻¹ * u * torus π (step b s)) by
        rw [tadd]; group, height_invariant hp _ hP hs, height_torus]

end Langlands.Shimura.ClozelPadicPlace.Lattice
