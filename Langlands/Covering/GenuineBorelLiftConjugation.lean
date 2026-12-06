import Langlands.Covering.BorelWeylFactorization
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingCells

/-! # Conjugation of the upper unitriangular lift on a Weyl plus subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global NumberField

universe u v

variable {r : ℕ}

section Ring

variable {R : Type u} [CommRing R] (P : Fin r → Fin r → Prop)
  (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)

include hP in
private theorem pattern_forbidden_power_entry (g : upperUnipotent r R) (m : ℕ)
    (hsmall : ∀ ij : UpperEntryPair r, unitriangularEntryGap ij < m → ¬ P ij.val.1 ij.val.2 →
      unitriangularEntryEquiv g ij = 0) :
    ∀ e : ℕ, ∀ ij : UpperEntryPair r, unitriangularEntryGap ij ≤ m → ¬ P ij.val.1 ij.val.2 →
      unitriangularEntryEquiv (g ^ e) ij = (e : R) * unitriangularEntryEquiv g ij := by
  intro e
  induction e with
  | zero =>
    intro ij _ _
    simp [Matrix.one_apply_ne ij.2.ne]
  | succ e ih =>
    intro ij hm hij
    rw [pow_succ, unitriangularEntryEquiv_mul, ih ij hm hij]
    have hs : (∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
        unitriangularEntryEquiv (g ^ e) ⟨(ij.1.1, k), k.2.1⟩ *
          unitriangularEntryEquiv g ⟨(k, ij.1.2), k.2.2⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hp : P ij.val.1 k.val
      · have hk := (unitriangularEntryGap_right ij k.2.1 k.2.2).trans_le hm
        rw [hsmall _ hk (fun h => hij (hP hp h)), mul_zero]
      · have hk := (unitriangularEntryGap_left ij k.2.1 k.2.2).trans_le hm
        rw [ih _ hk.le hp, hsmall _ hk hp, mul_zero, zero_mul]
    rw [hs, add_zero, Nat.cast_succ, add_mul, one_mul]

private theorem mem_pattern_of_pow {e : ℕ} (he : IsUnit (e : R)) {g : upperUnipotent r R}
    (hg : g ^ e ∈ unitriangularPattern P hP) : g ∈ unitriangularPattern P hP := by
  have h (m : ℕ) : ∀ ij : UpperEntryPair r, unitriangularEntryGap ij < m →
      ¬ P ij.val.1 ij.val.2 → unitriangularEntryEquiv g ij = 0 := by
    induction m with
    | zero => intro ij hj; omega
    | succ m ih =>
      intro ij hj hp
      have hm : unitriangularEntryGap ij ≤ m := Nat.lt_succ_iff.mp hj
      have heq := (pattern_forbidden_power_entry P hP g m ih e ij hm hp).symm.trans (hg ij hp)
      have h' := congrArg (fun x : R => ↑he.unit⁻¹ * x) heq
      have hd : (↑he.unit⁻¹ : R) * (e : R) = 1 := calc
        _ = (↑he.unit⁻¹ : R) * ↑he.unit := congrArg _ he.unit_spec.symm
        _ = 1 := he.unit.inv_mul
      simpa only [← mul_assoc, hd, one_mul, mul_zero] using h'
  exact fun ij => h _ ij (Nat.lt_succ_self _)

/-- The upper unitriangular group and each transitive pattern subgroup have surjective
power maps at a unit exponent. -/
theorem pattern_pow_surjective [TopologicalSpace R] [IsTopologicalRing R]
    (e : ℕ) (he : IsUnit (e : R)) :
    Function.Surjective (fun g : unitriangularPattern (R := R) P hP => g ^ e) := by
  intro g
  obtain ⟨a, ha⟩ := (upperUnipotentUnitPowerHomeomorph e he).surjective g.val
  change a ^ e = g.val at ha
  have hm : a ^ e ∈ unitriangularPattern P hP := ha ▸ g.property
  exact ⟨⟨a, mem_pattern_of_pow P hP he hm⟩, Subtype.ext ha⟩

variable (v : Equiv.Perm (Fin r))

/-- Conjugation by the permutation matrix sends the Weyl plus subgroup into the upper
unitriangular subgroup. -/
def weylPlusConjugate : WeylPlus R v →* upperUnipotent r R :=
  ((MulAut.conj (permutation r R v)).toMonoidHom.comp
    ((upperUnipotent r R).subtype.comp (WeylPlus R v).subtype)).codRestrict
    (upperUnipotent r R) (fun x =>
      ((mem_permutationUnipotentPlus_iff r R v _).1 ((weylPlusEquiv v x).property)).2)

@[simp] theorem weylPlusConjugate_val (x : WeylPlus R v) :
    (weylPlusConjugate v x).val = permutation r R v * x.val.val * (permutation r R v)⁻¹ := rfl

end Ring

section Cover

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

include U in
/-- Conjugating a lifted Weyl plus element by the lifted permutation agrees with lifting
its conjugate in the upper unitriangular group. -/
theorem borelLift_weylPlus_conjugate {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : ∀ x, p (l x) = x.val)
    (v : Equiv.Perm (Fin r)) (x : WeylPlus (Adeles K) v) :
    s (permutation r K v) * l x.val * (s (permutation r K v))⁻¹ = l (weylPlusConjugate v x) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : IsUnit (n : Adeles K) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnK).map (algebraMap K (Adeles K))
  let L₁ := (MulAut.conj (s (permutation r K v))).toMonoidHom.comp (l.comp (WeylPlus (Adeles K) v).subtype)
  let L₂ := l.comp (weylPlusConjugate v)
  have hproj (y : WeylPlus (Adeles K) v) : p (L₁ y) = p (L₂ y) := by
    change p (s (permutation r K v) * l y.val * (s (permutation r K v))⁻¹) = _
    simp only [L₂, MonoidHom.comp_apply, map_mul, map_inv, U.map_rational, CuspidalPairEisenstein.rational_permutation, hl,
      weylPlusConjugate_val]
  have hlift : L₁ = L₂ := hom_eq_of_pow_surjective hcent hpow
    (pattern_pow_surjective (weylPlusPattern v) (weylPlusTransitive v) n he) _ _ hproj
  exact DFunLike.congr_fun hlift x

end Cover

end Langlands.Covering.GenuineAutomorphic
