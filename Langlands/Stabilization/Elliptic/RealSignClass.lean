import Langlands.GaloisCohomology.Local.TateClassProof
import Langlands.FieldTheory.RealAlgebraicClosure

/-! # The sign cocycle as a Tate class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.RealSign

open CategoryTheory ClassFieldTheory.Local groupCohomology Tate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Two

variable {G : Type} [Group G] (A : Rep.{0} IntegralScalar.{0} G)
  (s : G) (hs : s ≠ 1) (h : ∀ g : G, g ≠ 1 → g = s)

private theorem casesTwo {s : G} (h : ∀ g : G, g ≠ 1 → g = s) (g : G) :
    g = 1 ∨ g = s := or_iff_not_imp_left.mpr (h g)

include hs h in
private theorem two_square : s * s = 1 := by
  by_contra he
  exact hs (mul_left_cancel ((h _ he).trans (mul_one s).symm))

open scoped Classical in
include hs h in
private theorem cocycle_neg (a : A) (ha : A.ρ s a = a) :
    (fun p : G × G => if p.1 = 1 ∨ p.2 = 1 then (0 : A) else a) ∈ cocycles₂ A := by
  classical
  rw [mem_cocycles₂_iff]
  intro g t u
  have hss := two_square s hs h
  rcases casesTwo h g with rfl | rfl <;> rcases casesTwo h t with rfl | rfl <;>
    rcases casesTwo h u with rfl | rfl <;> simp [hs, hss, ha]

include hs h in
private theorem zero_iff_norm (b : cocycles₂ A) :
    H2π A b = 0 ↔ ∃ x, A.ρ s x + x = b (s, s) + b (1, 1) := by
  classical
  rw [H2π_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrFun hc (1, 1)
    have h2 := congrFun hc (s, s)
    simp only [d₁₂_hom_apply, one_mul, map_one, Module.End.one_apply, sub_self, zero_add,
      two_square s hs h] at h1 h2
    refine ⟨c s, ?_⟩
    rw [← h2, ← h1]
    abel
  · rintro ⟨x, hx⟩
    refine ⟨fun g => if g = 1 then b (1, 1) else x, ?_⟩
    funext ⟨g, t⟩
    rw [d₁₂_hom_apply]
    have hss := two_square s hs h
    rcases casesTwo h g with rfl | rfl <;> rcases casesTwo h t with rfl | rfl <;>
      simp only [one_mul, mul_one, hss, hs, ite_true, ite_false, map_one,
        Module.End.one_apply, sub_self, zero_add, sub_add_cancel]
    · exact (cocycles₂_map_one_fst b _).symm
    · exact (cocycles₂_map_one_snd b _).symm
    · rw [sub_add_eq_add_sub, hx, add_sub_cancel_right]

include hs h in
private theorem two_class (w : A) (hw : w + w = 0)
    (hne : ∀ x, A.ρ s x + x ≠ w)
    (hgen : ∀ y, A.ρ s y = y → ∃ x, A.ρ s x + x = y ∨ A.ρ s x + x = y - w)
    (a : cocycles₂ A) (ha : a (s, s) = w) (ha1 : a (1, 1) = 0) :
    addOrderOf (H2π A a) = 2 ∧ ∀ y : H2 A, ∃ m : ℤ, y = m • H2π A a := by
  constructor
  · apply addOrderOf_eq_prime
    · rw [two_smul, ← map_add, zero_iff_norm A s hs h]
      refine ⟨0, ?_⟩
      change A.ρ s 0 + 0 = a (s, s) + a (s, s) + (a (1, 1) + a (1, 1))
      rw [map_zero, ha, ha1, hw, add_zero, add_zero]
    · rw [Ne, zero_iff_norm A s hs h, ha, ha1, add_zero]
      exact not_exists.mpr hne
  · intro y
    refine H2_induction_on y fun b => ?_
    have hb : A.ρ s (b (s, s) + b (1, 1)) = b (s, s) + b (1, 1) := by
      have he := (mem_cocycles₂_iff b).mp b.property s s s
      rw [two_square s hs h, cocycles₂_map_one_fst b s, cocycles₂_map_one_snd b s] at he
      rw [map_add, ← he, add_comm]
    obtain ⟨x, hx | hx⟩ := hgen _ hb
    · exact ⟨0, by rw [zero_smul]; exact (zero_iff_norm A s hs h b).mpr ⟨x, hx⟩⟩
    · refine ⟨1, ?_⟩
      rw [one_smul, ← sub_eq_zero, ← map_sub, zero_iff_norm A s hs h]
      refine ⟨x, ?_⟩
      change A.ρ s x + x = b (s, s) - a (s, s) + (b (1, 1) - a (1, 1))
      rw [ha, ha1, hx]
      abel

end Two

section Real

variable (K : Type) [Field K]
local notation "M" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "A" => unitsRepresentation K M

/-- The absolute Galois group of a field identified with the reals has order two. -/
theorem card_real [CharZero K] (e : K ≃+* ℝ) : Nat.card Γ = 2 := by
  have hd := FieldTheory.finrank_algebraicClosure_of_equiv_real e
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  exact (IsGalois.card_aut_eq_finrank K M).trans hd

private theorem no_norm [CharZero K] (e : K ≃+* ℝ) (s : Γ) (hs : s ≠ 1)
    (x : M) : s x * x ≠ -1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq x zero_lt_two
  have hd := FieldTheory.finrank_algebraicClosure_of_equiv_real e
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  obtain ⟨t, _, ht⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp (card_real K e)
  have hf : ∀ g : Γ, g (s r * r) = s r * r := by
    intro g
    by_cases hg : g = 1
    · rw [hg]; rfl
    rw [(ht g hg).trans (ht s hs).symm, map_mul, ← AlgEquiv.mul_apply,
      two_square s hs (fun u hu => (ht u hu).trans (ht s hs).symm), AlgEquiv.one_apply, mul_comm]
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).mpr hf
  intro he
  have hy2 : y ^ 2 = -1 := by
    apply (algebraMap K M).injective
    rw [map_pow, hy, mul_pow, ← map_pow, hr, he, map_neg, map_one]
  have hy' : e y ^ 2 = -1 := by rw [← map_pow, hy2, map_neg, map_one]
  linarith [sq_nonneg (e y)]

private theorem norm_or_neg (s : Γ) (y : Mˣ) (hy : s (y : M) = y) :
    ∃ x : Mˣ, s (x : M) * x = (y : M) ∨ s (x : M) * x = -(y : M) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y : M) zero_lt_two
  have h0 : x ≠ 0 := by
    intro h
    exact y.ne_zero (by simpa [h] using hx.symm)
  have hsq : (s x) ^ 2 = x ^ 2 := by rw [← map_pow, hx, hy]
  refine ⟨Units.mk0 x h0, ?_⟩
  change s x * x = _ ∨ s x * x = _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hr | hr
  · exact Or.inl (by rw [hr, ← pow_two, hx])
  · exact Or.inr (by rw [hr, neg_mul, ← pow_two, hx])

open scoped Classical in
/-- The normalized sign cocycle, nontrivial only on the pair of conjugations. -/
def signCocycle (hc : Nat.card Γ = 2) : cocycles₂ A :=
  ⟨fun p => if p.1 = 1 ∨ p.2 = 1 then 0 else Additive.ofMul (-1 : Mˣ), by
    obtain ⟨s, hs, h⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp hc
    apply cocycle_neg A s hs h
    apply Additive.toMul.injective
    apply Units.ext
    exact (map_neg s 1).trans (congrArg Neg.neg (map_one s))⟩

/-- The real sign class satisfies the subgroup hypotheses for Tate–Nakayama. -/
theorem isTateClass [CharZero K] (e : K ≃+* ℝ) [Fintype Γ] :
    IsTateClass A (H2π A (signCocycle K (card_real K e))) := by
  classical
  have hd := FieldTheory.finrank_algebraicClosure_of_equiv_real e
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  intro S
  let B := Rep.res S.subtype A
  constructor
  · let L := IntermediateField.fixedField S
    have hS : relativeGaloisSubgroup K L M = S :=
      (relativeGaloisSubgroup_intermediateField K M L).trans
        (IntermediateField.fixingSubgroup_fixedField S)
    rw [← hS]
    have : Subsingleton (relativeCohomology L M 1) := finiteRelativeH1Vanishing L M
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (relativeSubgroupCohomologyIso K L M 1).toLinearEquiv.symm.injective.subsingleton
  have hdvd := S.card_subgroup_dvd_card
  rw [card_real K e] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hS | hS
  · have : Subsingleton S := (Nat.card_eq_one_iff_unique.mp hS).1
    have : Subsingleton (groupCohomology B 2) := ModuleCat.subsingleton_of_isZero
      (isZero_groupCohomology_succ_of_subsingleton B 1)
    rw [hS]
    exact ⟨AddMonoid.addOrderOf_eq_one_iff.mpr (Subsingleton.elim _ _),
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨s, hs, h⟩ := (Nat.card_eq_two_iff' (1 : S)).mp hS
  have hs' : s.val ≠ 1 := fun he => hs (Subtype.ext he)
  let w : B := Additive.ofMul (-1 : Mˣ)
  let a := mapCocycles₂ S.subtype (𝟙 B) (signCocycle K (card_real K e))
  have hww : w + w = 0 := by
    change Additive.ofMul ((-1 : Mˣ) * -1) = Additive.ofMul 1
    rw [neg_mul_neg, one_mul]
  have hne (x : B) : B.ρ s x + x ≠ w := by
    intro he
    exact no_norm K e s.val hs' _ (congrArg (fun z : Additive Mˣ => (z.toMul : M)) he)
  have hgen (y : B) (hy : B.ρ s y = y) :
      ∃ x, B.ρ s x + x = y ∨ B.ρ s x + x = y - w := by
    let u : Mˣ := (show Additive Mˣ from y).toMul
    obtain ⟨x, hx | hx⟩ := norm_or_neg K s.val u (congrArg (fun z : Additive Mˣ => (z.toMul : M)) hy)
    · exact ⟨Additive.ofMul x, .inl (Additive.toMul.injective (Units.ext hx))⟩
    · refine ⟨Additive.ofMul x, .inr ?_⟩
      rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left hww]
      apply Additive.toMul.injective
      apply Units.ext
      change s.val (x : M) * x = (u : M) * -1
      rw [hx, mul_neg_one]
  have ha : a (s, s) = w := by
    change (if s.val = 1 ∨ s.val = 1 then (0 : B) else w) = w
    simp [hs']
  have ha1 : a (1, 1) = 0 := by
    change (if (1 : Γ) = 1 ∨ (1 : Γ) = 1 then (0 : B) else w) = 0
    simp
  rw [hS, H2π_comp_map_apply]
  exact two_class B s hs h w hww hne hgen a ha ha1

end Real

end Langlands.Stabilization.Elliptic.RealSign
