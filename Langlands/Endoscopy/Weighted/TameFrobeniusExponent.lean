import Langlands.Endoscopy.Weighted.TameKummerField
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.Ngo.Counting.CyclicCocycle
import Langlands.Ngo.Counting.LoopNormProof

/-! # Values of unramified cocycles through the residue action -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open IsLocalRing Langlands.LocalGalois Langlands.LocalGalois.Separable Henniart.Laumon
open Langlands.Ngo.Counting Langlands.Endoscopy.TwistedConjugacy

set_option backward.isDefEq.respectTransparency false

universe u

section Norms

/-- Frobenius norms are periodic modulo any `M` with `N_M(a) = 1`. -/
theorem frobeniusNorm_eq_of_modEq {P : Type*} [CommGroup P] (σ : P ≃* P) (a : P) {M : ℕ}
    (h : frobeniusNorm σ a M = 1) {m c : ℕ} (hmc : m ≡ c [MOD M]) :
    frobeniusNorm σ a m = frobeniusNorm σ a c := by
  have hmul : ∀ t, frobeniusNorm σ a (M * t) = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.mul_succ, frobeniusNorm_add, ih, h, Function.iterate_fixed (map_one σ), one_mul]
  have key : ∀ m c : ℕ, c ≤ m → m ≡ c [MOD M] →
      frobeniusNorm σ a m = frobeniusNorm σ a c := by
    intro m c hcm hmc
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hcm).mp hmc.symm
    rw [show m = c + M * t by omega, frobeniusNorm_add, hmul,
      Function.iterate_fixed (map_one σ), mul_one]
  rcases le_total c m with hcm | hmc'
  · exact key m c hcm hmc
  · exact (key c m hmc' hmc.symm).symm

/-- A cocycle trivial on a subgroup `I` takes the value `N_m(z(Fr))` at `Fr^m i`, `i ∈ I`. -/
theorem cocycle_pow_mul {Γ P : Type*} [Group Γ] [CommGroup P] [MulDistribMulAction Γ P]
    (z : Cocycle Γ P) {I : Subgroup Γ} (hzi : ∀ i : I, z.val i.val = 1) (Fr : Γ) (m : ℕ)
    {i : Γ} (hi : i ∈ I) :
    z.val (Fr ^ m * i) = frobeniusNorm (MulDistribMulAction.toMulEquiv P Fr) (z.val Fr) m := by
  have hpow : ∀ m : ℕ, z.val (Fr ^ m) =
      frobeniusNorm (MulDistribMulAction.toMulEquiv P Fr) (z.val Fr) m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact hzi ⟨1, I.one_mem⟩
    | succ m ih =>
      rw [pow_succ', z.prop, ih]
      rfl
  rw [z.prop, hpow, hzi ⟨i, hi⟩, smul_one, mul_one]

end Norms

section Residue

variable (k : Type*) [Field k] [Finite k]

theorem ringChar_dvd_natCard : ringChar k ∣ Nat.card k := by
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact ringChar.dvd (FiniteField.cast_card_eq_zero k)

theorem one_lt_natCard : 1 < Nat.card k :=
  Finite.one_lt_card_iff_nontrivial.mpr inferInstance

/-- The integer `q ^ M - 1`, where `q` is the order of `k`, as a tame index. -/
def frobeniusIndex (M : ℕ) (hM : 0 < M) : TameIndex (ringChar k) :=
  ⟨Nat.card k ^ M - 1, by
    have := Nat.one_lt_pow hM.ne' (one_lt_natCard k)
    omega, by
    intro h
    have hp := CharP.char_is_prime k (ringChar k)
    have h1 : ringChar k ∣ Nat.card k ^ M := dvd_pow (ringChar_dvd_natCard k) hM.ne'
    have h2 := Nat.dvd_sub h1 h
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by have := one_lt_natCard k; omega))] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)⟩

theorem frobeniusIndex_val (M : ℕ) (hM : 0 < M) :
    (frobeniusIndex k M hM).val = Nat.card k ^ M - 1 := rfl

variable {k}

/-- The arithmetic Frobenius raises to the power `q`. -/
theorem arithmetic_pow_apply (m : ℕ) (x : AlgebraicClosure k) :
    (Galois.FiniteField.arithmetic k (AlgebraicClosure k) ^ m) x = x ^ (Nat.card k ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, Galois.FiniteField.arithmetic_apply, ← pow_mul,
      pow_succ]

/-- If `x ^ (q ^ m) = x ^ (q ^ c)` for all `(q ^ M - 1)`-th roots of unity `x` in `k̄`, then
`m ≡ c [MOD M]`. -/
theorem modEq_of_pow_natCard_pow {M : ℕ} (hM : 0 < M) {m c : ℕ}
    (h : ∀ x : AlgebraicClosure k, x ^ (Nat.card k ^ M - 1) = 1 →
      x ^ (Nat.card k ^ m) = x ^ (Nat.card k ^ c)) :
    m ≡ c [MOD M] := by
  set q := Nat.card k with hq
  have hq1 : 1 < q := one_lt_natCard k
  have hN : ¬ ringChar k ∣ q ^ M - 1 := (frobeniusIndex k M hM).prop.2
  have : NeZero ((q ^ M - 1 : ℕ) : AlgebraicClosure k) := ⟨by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
    exact (map_ne_zero _).mpr fun h0 => hN ((ringChar.spec k _).mp h0)⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) (q ^ M - 1)
  have hω0 : ω ≠ 0 := hω.ne_zero (by
    have := Nat.one_lt_pow hM.ne' hq1
    omega)
  have hpow' : ∀ m c : ℕ, c ≤ m → ω ^ (q ^ m) = ω ^ (q ^ c) →
      q ^ m ≡ q ^ c [MOD q ^ M - 1] := by
    intro m c hcm hmc
    have hle : q ^ c ≤ q ^ m := Nat.pow_le_pow_right (by omega) hcm
    have h1 : ω ^ (q ^ m - q ^ c) = 1 := by
      rw [pow_sub₀ ω hω0 hle, hmc, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    exact ((Nat.modEq_iff_dvd' hle).mpr ((hω.pow_eq_one_iff_dvd _).mp h1)).symm
  have hcop : Nat.Coprime (q ^ M - 1) q := by
    have hle : 1 ≤ q ^ M := Nat.one_le_pow _ _ (by omega)
    have ha := Nat.gcd_dvd_left (q ^ M - 1) q
    have hb := Nat.gcd_dvd_right (q ^ M - 1) q
    have hc : Nat.gcd (q ^ M - 1) q ∣ q ^ M := dvd_pow hb hM.ne'
    have hd := Nat.dvd_sub hc ha
    rw [Nat.sub_sub_self hle] at hd
    exact Nat.dvd_one.mp hd
  have key : ∀ m c : ℕ, c ≤ m → q ^ m ≡ q ^ c [MOD q ^ M - 1] → m ≡ c [MOD M] := by
    intro m c hcm hmc
    have hle : q ^ c ≤ q ^ m := Nat.pow_le_pow_right (by omega) hcm
    have h1 := (Nat.modEq_iff_dvd' hle).mp hmc.symm
    have h2 : q ^ m - q ^ c = q ^ c * (q ^ (m - c) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hcm]
    rw [h2] at h1
    have h3 : q ^ M - 1 ∣ q ^ (m - c) - 1 := (hcop.pow_right c).dvd_of_dvd_mul_left h1
    have h4 := Nat.pow_sub_one_gcd_pow_sub_one q M (m - c)
    rw [Nat.gcd_eq_left h3] at h4
    have h5 : q ^ M = q ^ Nat.gcd M (m - c) := by
      have := Nat.one_le_pow M q (by omega)
      have := Nat.one_le_pow (Nat.gcd M (m - c)) q (by omega)
      omega
    have h6 : M = Nat.gcd M (m - c) := Nat.pow_right_injective hq1 h5
    have h7 : M ∣ m - c := by
      rw [h6]
      exact Nat.gcd_dvd_right _ _
    exact ((Nat.modEq_iff_dvd' hcm).mpr h7).symm
  have hpow := h ω hω.pow_eq_one
  rcases le_total c m with hcm | hmc
  · exact key m c hcm (hpow' m c hcm hpow)
  · exact (key c m hmc (hpow' c m hmc hpow.symm)).symm

end Residue

section Field

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}
  (B : TameFrame A)

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Density of Frobenius powers times inertia, with control on roots of unity: every open
set containing `g` contains some `Fr^m i` (`i` in inertia) that agrees with `g` on the
`N`-th roots of unity. -/
theorem TameFrame.exists_frobenius_pow_mul_mem (B : TameFrame A) {Fr : Gal(Ω/F)}
    (hFr : IsFrobeniusLift (separableInertia F) Fr) (N : TameIndex (ringChar k))
    (g : Gal(Ω/F)) {W : Set Gal(Ω/F)} (hW : IsOpen W) (hg : g ∈ W) :
    ∃ m : ℕ, ∃ i ∈ separableInertia F, Fr ^ m * i ∈ W ∧
      ∀ ζ : Ω, ζ ^ N.val = 1 → (Fr ^ m * i) ζ = g ζ := by
  let V : Set Gal(Ω/F) := W ∩
    (fun σ => g⁻¹ * σ) ⁻¹' ((B.kummerField N).fixingSubgroup : Set Gal(Ω/F))
  have hV : IsOpen V := hW.inter
    ((IntermediateField.fixingSubgroup_isOpen (B.kummerField N)).preimage
      (continuous_const.mul continuous_id))
  have hne : V.Nonempty := ⟨g, hg, by
    change g⁻¹ * g ∈ (B.kummerField N).fixingSubgroup
    rw [inv_mul_cancel]
    exact one_mem _⟩
  obtain ⟨σ, ⟨hσW, hσfix⟩, m, i, rfl⟩ := hFr.1.inter_open_nonempty V hV hne
  refine ⟨m, i.val, i.prop, hσW, fun ζ hζ => ?_⟩
  have hz := B.mem_kummerField_of_pow_eq_one N hζ
  have h1 : (g⁻¹ * (Fr ^ m * i.val)) ζ = ζ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσfix ζ hz
  rw [AlgEquiv.mul_apply] at h1
  calc (Fr ^ m * i.val) ζ = g (g⁻¹ ((Fr ^ m * i.val) ζ)) := by
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    _ = g ζ := by rw [h1]

/-- Two automorphisms agreeing on the `N`-th roots of unity have the same residue action
on the `N`-th roots of unity of `k̄`. -/
theorem TameFrame.residueAut_eq_of_roots {g h : Gal(Ω/F)} {N : TameIndex (ringChar k)}
    (hgh : ∀ ζ : Ω, ζ ^ N.val = 1 → h ζ = g ζ) {x : AlgebraicClosure k}
    (hx : x ^ N.val = 1) : B.residueAut h x = B.residueAut g x := by
  obtain ⟨u, hu, rfl⟩ := B.exists_rootOfUnity_lift hx
  rw [B.residueAut_apply h (coe_unramifiedIntegerMap h u),
    B.residueAut_apply g (coe_unramifiedIntegerMap g u)]
  congr 2
  apply fixedFieldIntegers_ext
  rw [coe_unramifiedIntegerMap, coe_unramifiedIntegerMap]
  apply hgh
  simpa using congrArg (fun v : O => ((v : U) : Ω)) hu

/-- Every automorphism acts on the `(q ^ M - 1)`-th roots of unity of `k̄` as a power of
the arithmetic Frobenius. -/
theorem TameFrame.exists_frobenius_exponent {Fr : Gal(Ω/F)}
    (hFr : IsFrobeniusLift (separableInertia F) Fr)
    (hres : B.residueAut Fr = Galois.FiniteField.arithmetic k (AlgebraicClosure k)) {M : ℕ} (hM : 0 < M)
    (g : Gal(Ω/F)) :
    ∃ c : ℕ, ∀ x : AlgebraicClosure k, x ^ (Nat.card k ^ M - 1) = 1 →
      B.residueAut g x = x ^ (Nat.card k ^ c) := by
  obtain ⟨m, i, hi, -, hroots⟩ :=
    B.exists_frobenius_pow_mul_mem hFr (frobeniusIndex k M hM) g isOpen_univ (Set.mem_univ g)
  refine ⟨m, fun x hx => ?_⟩
  have e1 := B.residueAut_eq_of_roots hroots (x := x) hx
  rw [map_mul, map_pow, hres, (B.residueAut_eq_one_iff i).mpr hi, mul_one,
    arithmetic_pow_apply] at e1
  exact e1.symm

/-- A locally constant cocycle trivial on inertia, whose Frobenius norm of order `M` at
`z(Fr)` is trivial, takes the value `N_c(z(Fr))` at every `g` whose residue action on the
`(q ^ M - 1)`-th roots of unity is the `c`-th power of the arithmetic Frobenius. -/
theorem TameFrame.cocycle_eq_frobeniusNorm {P : Type*} [CommGroup P]
    [MulDistribMulAction Gal(Ω/F) P] {Fr : Gal(Ω/F)}
    (hFr : IsFrobeniusLift (separableInertia F) Fr)
    (hres : B.residueAut Fr = Galois.FiniteField.arithmetic k (AlgebraicClosure k))
    (z : Cocycle Gal(Ω/F) P) (hz : IsLocallyConstant z.val)
    (hzi : ∀ i : separableInertia F, z.val i.val = 1) {M : ℕ} (hM : 0 < M)
    (hper : frobeniusNorm (MulDistribMulAction.toMulEquiv P Fr) (z.val Fr) M = 1)
    (g : Gal(Ω/F)) {c : ℕ}
    (hc : ∀ x : AlgebraicClosure k, x ^ (Nat.card k ^ M - 1) = 1 →
      B.residueAut g x = x ^ (Nat.card k ^ c)) :
    z.val g = frobeniusNorm (MulDistribMulAction.toMulEquiv P Fr) (z.val Fr) c := by
  obtain ⟨m, i, hi, hW, hroots⟩ := B.exists_frobenius_pow_mul_mem hFr (frobeniusIndex k M hM) g
    (W := z.val ⁻¹' {z.val g}) (hz.isOpen_fiber _) rfl
  have hmc : m ≡ c [MOD M] := by
    refine modEq_of_pow_natCard_pow (k := k) hM fun x hx => ?_
    have e1 := B.residueAut_eq_of_roots hroots (x := x) hx
    rw [map_mul, map_pow, hres, (B.residueAut_eq_one_iff i).mpr hi, mul_one,
      arithmetic_pow_apply] at e1
    rw [e1, hc x hx]
  have hzm := cocycle_pow_mul z hzi Fr m hi
  rw [← (hW : z.val (Fr ^ m * i) = z.val g), hzm]
  exact frobeniusNorm_eq_of_modEq _ _ hper hmc

end Field

end Langlands.Endoscopy.Weighted
