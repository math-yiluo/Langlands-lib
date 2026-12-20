import Langlands.Endoscopy.Weighted.ParameterPrime
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Ngo.Nonstandard.RootScalingProof
import Langlands.Ngo.GoodCharacteristicProof
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Clearing character denominators and comparing the order of root values -/

noncomputable section
open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v

private theorem clears_rationalization {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ n : ℕ, 0 < n ∧ ∃ m, ratMap M m = n • x := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro q m
    refine ⟨q.den, q.den_pos, q.num • m, ?_⟩
    have he : q ⊗ₜ[ℤ] m = q • ratMap M m := by
      change _ = q • ((1 : ℚ) ⊗ₜ[ℤ] m)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  · intro x y hx hy
    obtain ⟨n, hn, a, ha⟩ := hx
    obtain ⟨m, hm, b, hb⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, m • a + n • b, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, ha, hb, smul_add, ← mul_smul, mul_comm m n, ← mul_smul]

private theorem full_index_pos {V M N : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]
    (f : M →+ V) (g : N →+ V) (e : (ℚ ⊗[ℤ] M) ≃ₗ[ℚ] V)
    (hf : ∀ m, f m = e (ratMap M m)) : 0 < f.range.relIndex g.range := by
  let Q := g.range ⧸ f.range.addSubgroupOf g.range
  have : AddGroup.FG N := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : AddGroup.FG g.range := AddGroup.fg_of_surjective g.rangeRestrict_surjective
  have : Finite Q := by
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn, m, hm⟩ := clears_rationalization (e.symm x.val)
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change n • x.val ∈ f.range
    exact ⟨m, by rw [hf, hm, map_nsmul, LinearEquiv.apply_symm_apply]⟩
  exact Nat.card_pos (α := Q)

variable {A B : BasedDatum} {ψ : Isogeny A B}
  {k : Type v} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The modulus gives only finitely many excluded primes. -/
theorem parameterModulus_pos (ψ : Isogeny A B) : 0 < parameterModulus ψ := by
  have := Langlands.Ngo.finite_weylGroup A.datum
  have := Langlands.Ngo.finite_weylGroup B.datum
  let f := (ratMap A.X).toAddMonoidHom
  let g := ψ.pull.toLinearMap.toAddMonoidHom.comp (ratMap B.X).toAddMonoidHom
  exact Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (full_index_pos g f ψ.pull fun _ => rfl)
      (full_index_pos f g (LinearEquiv.refl ℚ A.XQ) fun _ => rfl)))
    (Nat.mul_pos Nat.card_pos Nat.card_pos)

theorem FieldFrame.residue_char (C : FieldFrame k F) :
    ringChar (LocalField.ResidueField F) = ringChar k := by
  have : CharP (LocalField.ResidueField F) (ringChar k) :=
    charP_of_injective_ringHom C.residue.symm.toRingHom.injective _
  exact ringChar.eq _ _

/-- An integer prime to the residue characteristic has order zero even in
mixed characteristic and without any bound on ramification. -/
theorem FieldFrame.ord_natCast (C : FieldFrame k F) (n : ℕ) (hn : ¬ ringChar k ∣ n) :
    FML.ord F (n : F) = 0 := by
  have hx : ¬ (n : FML.ringOfIntegers F) ∈ IsLocalRing.maximalIdeal (FML.ringOfIntegers F) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact mt (ringChar.spec (LocalField.ResidueField F) n).mp (C.residue_char.symm ▸ hn)
  rw [FML.mem_maximalIdeal_iff_ord_pos, Subring.coe_natCast] at hx
  refine le_antisymm (not_lt.mp hx) ((FML.ord_nonneg_iff_mem_integer F _).mpr ?_)
  simpa only [Subring.coe_natCast] using (n : FML.ringOfIntegers F).property

theorem FieldFrame.natCast_unit (C : FieldFrame k F) (n : ℕ) (hn : ¬ ringChar k ∣ n) :
    IsUnit (n : F) := by
  apply isUnit_iff_ne_zero.mpr
  apply (FML.ord_ne_top_iff F).mp
  rw [C.ord_natCast n hn]
  simp

theorem ParameterUnits.map {K L : Type*} [Field K] [Field L]
    (h : ParameterUnits ψ K) (f : K →+* L) : ParameterUnits ψ L := by
  simpa only [ParameterUnits, ToralUnits, map_natCast, map_ofNat] using
    And.intro (And.intro (h.1.1.map f) (And.intro (h.1.2.1.map f) (h.1.2.2.map f)))
      (And.intro (h.2.1.map f) (h.2.2.map f))

theorem toralTransport_root {K : Type*} [Field K] {i : A.I} {j : B.I} {q : ℚ}
    (h : ToralUnits ψ K) (hs : ScalesRoot ψ i j q) (hd : IsUnit (q.den : K))
    (X : ToralPoint A K) :
    toralTransport ψ K h X (B.datum.root j) = rootMultiplier K q * X (A.datum.root i) := by
  have he : ψ.pull (ratMap B.X (q.den • B.datum.root j)) =
      ratMap A.X (q.num • A.datum.root i) := by
    rw [map_nsmul, map_nsmul, hs.2, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul, map_smul]
  have ha := toralTransport_eval h X he
  rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at ha
  unfold rootMultiplier
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne_zero, mul_comm]
  exact ha

theorem FieldFrame.ord_rootMultiplier (C : FieldFrame k F) {q : ℚ} (hq : 0 < q)
    (hn : ¬ ringChar k ∣ q.num.natAbs) (hd : ¬ ringChar k ∣ q.den) :
    FML.ord F (rootMultiplier F q) = 0 := by
  have hnum : FML.ord F (q.num : F) = 0 := by
    have e : (q.num : F) = (q.num.natAbs : F) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]
    rw [e, C.ord_natCast _ hn]
  have hmul : rootMultiplier F q * (q.den : F) = (q.num : F) :=
    div_mul_cancel₀ _ (C.natCast_unit _ hd).ne_zero
  rw [← hmul, FML.ord_mul, C.ord_natCast _ hd, add_zero] at hnum
  exact hnum

/-- A prime outside the modulus works over any local field with the chosen
residue coordinates and for every depth of its tame grading. -/
theorem parameterPrime {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type v} [Field k] [Finite k] {C : FieldFrame k F} (E : TameFrame C) :
    ParameterPrimeStatement ψ E := by
  refine ⟨parameterModulus_pos ψ, ?_⟩
  intro hp
  have prime := CharP.prime_ringChar k
  simp only [parameterModulus, prime.dvd_mul, not_or] at hp
  obtain ⟨⟨h2, h₁, h₂⟩, hA, hB⟩ := hp
  have hg : GoodPrime ψ (ringChar k) := ⟨prime, h₁, h₂⟩
  have uF : ParameterUnits ψ F :=
    ⟨⟨C.natCast_unit _ h₁, C.natCast_unit _ h₂, by simpa using C.natCast_unit 2 h2⟩,
      C.natCast_unit _ hA, C.natCast_unit _ hB⟩
  have unit (n : ℕ) (hn : ¬ ringChar k ∣ n) : IsUnit (n : k) :=
    isUnit_iff_ne_zero.mpr (mt (ringChar.spec k n).mp hn)
  have uk : ParameterUnits ψ k :=
    ⟨⟨unit _ h₁, unit _ h₂, by simpa using unit 2 h2⟩, unit _ hA, unit _ hB⟩
  refine ⟨by rw [C.residue_char]; exact hg, hA, hB, uF, uF.map (algebraMap F E.tameField),
    uF.map (algebraMap F (SeparableClosure F)), uk.map (algebraMap k (AlgebraicClosure k)),
    C.ord_natCast, ?_⟩
  obtain ⟨n, f, g, hn, hf, hgf⟩ := denominator ψ _ hg
  have h2n : ¬ ringChar k ∣ 2 * n := fun h => (prime.dvd_mul.mp h).elim h2 hn
  obtain ⟨σ, q, hs⟩ := rootScaling ψ
  refine ⟨σ, q, fun j => ?_⟩
  obtain ⟨hscale, hd, hnum⟩ := hs j
  have hd' : ¬ ringChar k ∣ (q j).den :=
    fun h => h2n (h.trans (hd n ⟨_, (hf _).symm⟩))
  have hn' : ¬ ringChar k ∣ (q j).num.natAbs :=
    fun h => h2n (h.trans (hnum n ⟨_, (hgf _).symm⟩))
  refine ⟨hscale, hn', hd', C.ord_rootMultiplier hscale.1 hn' hd', fun h X =>
    toralTransport_root h hscale ?_ X⟩
  simpa only [map_natCast] using (C.natCast_unit _ hd').map (algebraMap F (SeparableClosure F))

end Langlands.Endoscopy.Weighted
