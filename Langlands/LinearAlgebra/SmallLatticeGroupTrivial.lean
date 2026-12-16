import Langlands.MathlibBase

/-! # Finite groups without small-index subgroups acting on lattices of rank at most four

A finite group with no proper subgroup of index at most four acts trivially on a free
`ℤ`-module of rank at most three, and on one of rank four that has a stable sublattice
containing the doubled lattice, not contained in it, and proper
(`SmallLatticeGroupTrivialStatement`, proved by `smallLatticeGroupTrivial`). -/

namespace Langlands.LinearAlgebra.SmallLattice

open MulAction

section Finite

variable {Γ A : Type*} [Group Γ] [AddCommGroup A] [DistribMulAction Γ A]

/-- The linear map induced on the quotient by a stable subgroup. -/
def quotientMap (W : Submodule ℤ A) (hW : ∀ (g : Γ), ∀ x ∈ W, g • x ∈ W) (g : Γ) :
    (A ⧸ W) →ₗ[ℤ] (A ⧸ W) :=
  W.mapQ W ((DistribSMul.toAddMonoidHom A g).toIntLinearMap)
    (fun x hx => Submodule.mem_comap.mpr (hW g x hx))

theorem quotientMap_mk (W : Submodule ℤ A) (hW : ∀ (g : Γ), ∀ x ∈ W, g • x ∈ W) (g : Γ)
    (x : A) : quotientMap W hW g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g • x) :=
  rfl

/-- The action induced on the quotient by a stable subgroup. -/
@[reducible] def quotientAction (W : Submodule ℤ A) (hW : ∀ (g : Γ), ∀ x ∈ W, g • x ∈ W) :
    DistribMulAction Γ (A ⧸ W) where
  smul g v := quotientMap W hW g v
  one_smul v := Submodule.Quotient.induction_on W v fun x =>
    (quotientMap_mk W hW 1 x).trans (congrArg (Submodule.Quotient.mk (p := W)) (one_smul Γ x))
  mul_smul g h v := Submodule.Quotient.induction_on W v fun x =>
    (quotientMap_mk W hW (g * h) x).trans
      (congrArg (Submodule.Quotient.mk (p := W)) (mul_smul g h x))
  smul_zero g := (quotientMap W hW g).map_zero
  smul_add g v w := (quotientMap W hW g).map_add v w

/-- The action restricted to a stable subgroup. -/
@[reducible] def subAction (W : Submodule ℤ A) (hW : ∀ (g : Γ), ∀ x ∈ W, g • x ∈ W) :
    DistribMulAction Γ W where
  smul g x := ⟨g • x.1, hW g x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul Γ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)

theorem smul_eq_of_ncard_orbit_le (hne : ∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤)
    (a : A) (h : (orbit Γ a).ncard ≤ 4) (g : Γ) : g • a = a := by
  have hs : stabilizer Γ a = ⊤ := hne _ (by rw [index_stabilizer]; exact h)
  have hg : g ∈ stabilizer Γ a := hs ▸ Subgroup.mem_top g
  exact hg

theorem orbit_subset_compl_zero {a : A} (ha : a ≠ 0) : orbit Γ a ⊆ ({0}ᶜ : Set A) := by
  rintro _ ⟨g, rfl⟩ h0
  apply ha
  have : g⁻¹ • g • a = g⁻¹ • (0 : A) := congrArg (g⁻¹ • ·) h0
  rwa [inv_smul_smul, smul_zero] at this

theorem ncard_compl_zero [Finite A] : ({0}ᶜ : Set A).ncard = Nat.card A - 1 := by
  rw [Set.ncard_compl, Set.ncard_singleton]

/-- A module with at most four elements, for a group in which every subgroup of index at
most four is the whole group, is fixed pointwise. -/
theorem smul_eq_of_card_le_four [Finite A] (hne : ∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤)
    (hA : Nat.card A ≤ 4) (g : Γ) (a : A) : g • a = a := by
  by_cases ha : a = 0
  · rw [ha, smul_zero]
  · refine smul_eq_of_ncard_orbit_le hne a ?_ g
    have := Set.ncard_le_ncard (orbit_subset_compl_zero (Γ := Γ) ha) (Set.toFinite _)
    rw [ncard_compl_zero] at this
    omega

/-- A module with eight elements, for a finite group in which every subgroup of index at
most four is the whole group, has a nonzero fixed element, unless seven divides the order
of the group. -/
theorem exists_fixed_or_seven_dvd [Finite A] [Finite Γ]
    (hne : ∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤) (hA : Nat.card A = 8) :
    (∃ a : A, a ≠ 0 ∧ ∀ g : Γ, g • a = a) ∨ 7 ∣ Nat.card Γ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h7⟩ := hcon
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by rw [hA]; decide)
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hsub := orbit_subset_compl_zero (Γ := Γ) ha
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_compl_zero, hA] at hle
  have hdvd : (orbit Γ a).ncard ∣ Nat.card Γ := by
    rw [← index_stabilizer]; exact Subgroup.index_dvd_card _
  have hge : 5 ≤ (orbit Γ a).ncard := by
    by_contra hlt
    exact h1 ⟨a, ha, smul_eq_of_ncard_orbit_le hne a (by omega)⟩
  have hne7 : (orbit Γ a).ncard ≠ 7 := fun h => h7 (h ▸ hdvd)
  have hdiff : (({0}ᶜ : Set A) \ orbit Γ a).ncard = 7 - (orbit Γ a).ncard := by
    rw [Set.ncard_sdiff hsub (Set.toFinite _), ncard_compl_zero, hA]
  have hpos : 0 < (({0}ᶜ : Set A) \ orbit Γ a).ncard := by rw [hdiff]; omega
  obtain ⟨b, hb0, hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  have hbsub : orbit Γ b ⊆ ({0}ᶜ : Set A) \ orbit Γ a := by
    intro c hc
    refine ⟨orbit_subset_compl_zero (Γ := Γ) hb0 hc, fun hca => hb ?_⟩
    have hab : orbit Γ b = orbit Γ a :=
      (orbit_eq_iff.mpr hc).symm.trans (orbit_eq_iff.mpr hca)
    rw [← hab]
    exact mem_orbit_self b
  have hble := Set.ncard_le_ncard hbsub (Set.toFinite _)
  exact h1 ⟨b, hb0, smul_eq_of_ncard_orbit_le hne b (by omega)⟩

theorem card_eq_two_pow [Finite A] (h2 : ∀ a : A, a + a = 0) : ∃ n : ℕ, Nat.card A = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Multiplicative A) := fun a => ⟨1, by
    rw [pow_one, sq]
    exact congrArg Multiplicative.ofAdd (h2 a.toAdd)⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  exact ⟨n, hn⟩

/-- Let `Γ` be a finite group in which every subgroup of index at most four is the whole
group and whose order is not divisible by seven. On a two-torsion `Γ`-module with at most
eight elements, squares act trivially. -/
theorem sq_smul_eq_of_card_le_eight [Finite A] [Finite Γ]
    (hne : ∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤) (h7 : ¬ 7 ∣ Nat.card Γ)
    (h2 : ∀ a : A, a + a = 0) (hA : Nat.card A ≤ 8) (g : Γ) (x : A) : g • g • x = x := by
  obtain ⟨n, hn⟩ := card_eq_two_pow h2
  have hn3 : n ≤ 3 := by
    by_contra hlt
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_cases h4 : Nat.card A ≤ 4
  · rw [smul_eq_of_card_le_four hne h4, smul_eq_of_card_le_four hne h4]
  have h8 : Nat.card A = 8 := by
    interval_cases n <;> omega
  obtain ⟨a, ha0, ha⟩ := (exists_fixed_or_seven_dvd hne h8).resolve_right h7
  let W : Submodule ℤ A := Submodule.span ℤ {a}
  have hW : ∀ (g : Γ), ∀ x ∈ W, g • x ∈ W := by
    intro g x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_comm, ha]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have hfixW : ∀ (g : Γ), ∀ x ∈ W, g • x = x := by
    intro g x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_comm, ha]
  let _ := quotientAction W hW
  have : Finite (A ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  have hcard := Submodule.card_eq_card_quotient_mul_card W
  have hW2 : 2 ≤ Nat.card W := by
    have : Nontrivial W :=
      ⟨⟨⟨a, Submodule.mem_span_singleton_self a⟩, 0, fun h => ha0 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have hq : Nat.card (A ⧸ W) ≤ 4 := by
    rw [h8] at hcard
    by_contra hlt
    have : 2 * 5 ≤ Nat.card W * Nat.card (A ⧸ W) := Nat.mul_le_mul hW2 (by omega)
    omega
  have hmem : g • x - x ∈ W := by
    have h := smul_eq_of_card_le_four hne hq g (Submodule.Quotient.mk (p := W) x)
    have h' : Submodule.Quotient.mk (p := W) (g • x) = Submodule.Quotient.mk x := h
    exact (Submodule.Quotient.eq W).mp h'
  have h3 := hfixW g _ hmem
  rw [smul_sub] at h3
  have h4' := h2 (g • x)
  have h5 := h2 x
  calc g • g • x = (g • g • x - g • x) + g • x := by abel
    _ = (g • x - x) + g • x := by rw [h3]
    _ = (g • x + g • x) - (x + x) + x := by abel
    _ = x := by rw [h4', h5]; abel

/-- Let `Γ` be a finite group in which every subgroup of index at most four is the whole
group and whose order is not divisible by seven. On a two-torsion `Γ`-module with at most
sixteen elements and a proper nonzero stable subgroup, fourth powers act trivially. -/
theorem pow_four_smul_eq_of_stable [Finite A] [Finite Γ]
    (hne : ∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤) (h7 : ¬ 7 ∣ Nat.card Γ)
    (h2 : ∀ a : A, a + a = 0) (hA : Nat.card A ≤ 16)
    (W : Submodule ℤ A) (hW : ∀ (g : Γ), ∀ x ∈ W, g • x ∈ W) (hbot : W ≠ ⊥) (htop : W ≠ ⊤)
    (g : Γ) (x : A) : g • g • g • g • x = x := by
  have : Finite (A ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  have hcard := Submodule.card_eq_card_quotient_mul_card W
  have hW2 : 2 ≤ Nat.card W := by
    have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr hbot
    exact Finite.one_lt_card
  have hQ2 : 2 ≤ Nat.card (A ⧸ W) := by
    have : Nontrivial (A ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr htop
    exact Finite.one_lt_card
  have hW8 : Nat.card W ≤ 8 := by
    by_contra hlt
    have : 9 * 2 ≤ Nat.card W * Nat.card (A ⧸ W) := Nat.mul_le_mul (by omega) hQ2
    omega
  have hQ8 : Nat.card (A ⧸ W) ≤ 8 := by
    by_contra hlt
    have : 2 * 9 ≤ Nat.card W * Nat.card (A ⧸ W) := Nat.mul_le_mul hW2 (by omega)
    omega
  have hmem : ∀ y : A, g • g • y - y ∈ W := by
    intro y
    let _ := quotientAction W hW
    have h := sq_smul_eq_of_card_le_eight hne h7
      (fun v : A ⧸ W => Submodule.Quotient.induction_on W v fun z =>
        (congrArg (Submodule.Quotient.mk (p := W)) (h2 z)).trans (Submodule.Quotient.mk_zero W))
      hQ8 g (Submodule.Quotient.mk (p := W) y)
    have h' : Submodule.Quotient.mk (p := W) (g • g • y) = Submodule.Quotient.mk y := h
    exact (Submodule.Quotient.eq W).mp h'
  have hfix : ∀ w ∈ W, g • g • w = w := by
    intro w hw
    let _ := subAction W hW
    have h := sq_smul_eq_of_card_le_eight hne h7
      (fun v : W => Subtype.ext (h2 v.1)) hW8 g (⟨w, hw⟩ : W)
    exact congrArg Subtype.val h
  have h3 := hfix _ (hmem x)
  rw [smul_sub, smul_sub] at h3
  have h5 := h2 x
  have h6 := h2 (g • g • x)
  calc g • g • g • g • x = (g • g • g • g • x - g • g • x) + g • g • x := by abel
    _ = (g • g • x - x) + g • g • x := by rw [h3]
    _ = (g • g • x + g • g • x) - (x + x) + x := by abel
    _ = x := by rw [h6, h5]; abel

end Finite

section Lattice

variable {Γ Q : Type*} [Group Γ] [AddCommGroup Q] [DistribMulAction Γ Q]

variable (Q) in
/-- The submodule of multiples of a natural number. -/
abbrev multiples (n : ℕ) : Submodule ℤ Q := LinearMap.range (LinearMap.lsmul ℤ Q (n : ℤ))

theorem mem_multiples {n : ℕ} {x : Q} : x ∈ multiples Q n ↔ ∃ z : Q, (n : ℤ) • z = x :=
  LinearMap.mem_range

theorem smul_mem_multiples (n : ℕ) (g : Γ) (x : Q) (hx : x ∈ multiples Q n) :
    g • x ∈ multiples Q n := by
  obtain ⟨z, rfl⟩ := mem_multiples.mp hx
  exact mem_multiples.mpr ⟨g • z, (smul_comm g (n : ℤ) z).symm⟩

theorem pow_smul_sub_mem (n : ℕ) (g : Γ) (h : ∀ x : Q, g • x - x ∈ multiples Q n) (i : ℕ)
    (x : Q) : g ^ i • x - x ∈ multiples Q n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : g ^ (i + 1) • x - x = (g • (g ^ i • x) - g ^ i • x) + (g ^ i • x - x) := by
      rw [pow_succ', mul_smul]; abel
    rw [this]
    exact add_mem (h _) ih

/-- An element of order prime to `n` that is congruent to the identity modulo `n` is
congruent to the identity modulo every power of `n`. -/
theorem exists_smul_sub_eq_pow_smul [Module.Free ℤ Q] {n m : ℕ} (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) (g : Γ) (hg : g ^ m = 1)
    (h : ∀ x : Q, g • x - x ∈ multiples Q n) (k : ℕ) :
    ∀ x : Q, ∃ z : Q, g • x - x = ((n : ℤ) ^ k) • z := by
  induction k with
  | zero => intro x; exact ⟨g • x - x, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨z, hz⟩ := ih x
    have hsum : ∑ i ∈ Finset.range m, g ^ i • (g • x - x) = 0 := by
      have hterm : ∀ i, g ^ i • (g • x - x) = g ^ (i + 1) • x - g ^ i • x := by
        intro i; rw [smul_sub, pow_succ, mul_smul]
      simp only [hterm]
      rw [Finset.sum_range_sub (fun i => g ^ i • x), hg]
      simp
    have hsum' : ((n : ℤ) ^ k) • ∑ i ∈ Finset.range m, g ^ i • z = 0 := by
      rw [Finset.smul_sum, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz, smul_comm]
    have hsz : ∑ i ∈ Finset.range m, g ^ i • z = 0 :=
      (smul_eq_zero.mp hsum').resolve_left (pow_ne_zero _ (by exact_mod_cast hn))
    have hmz : (m : ℤ) • z ∈ multiples Q n := by
      have h1 : (m : ℤ) • z = - ∑ i ∈ Finset.range m, (g ^ i • z - z) := by
        rw [Finset.sum_sub_distrib, hsz]
        simp
      rw [h1]
      exact neg_mem (sum_mem fun i _ => pow_smul_sub_mem n g h i z)
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hmn
    have hzmem : z ∈ multiples Q n := by
      have hzeq : z = a • ((m : ℤ) • z) + (n : ℤ) • (b • z) := by
        rw [smul_smul, smul_smul, ← add_smul, mul_comm (n : ℤ) b, hab, one_smul]
      rw [hzeq]
      exact add_mem (Submodule.smul_mem _ _ hmz) (mem_multiples.mpr ⟨b • z, rfl⟩)
    obtain ⟨z', rfl⟩ := mem_multiples.mp hzmem
    exact ⟨z', by rw [hz, pow_succ, mul_smul]⟩

/-- An element of a free module divisible by every power of `n ≥ 2` is zero. -/
theorem eq_zero_of_forall_pow_dvd [Module.Free ℤ Q] {n : ℕ} (hn : 2 ≤ n) (y : Q)
    (h : ∀ k : ℕ, ∃ z : Q, y = ((n : ℤ) ^ k) • z) : y = 0 := by
  let b := Module.Free.chooseBasis ℤ Q
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨z, hz⟩ := h (b.repr y i).natAbs
  have hdvd : ((n : ℤ) ^ (b.repr y i).natAbs) ∣ b.repr y i :=
    ⟨b.repr z i, by conv_lhs => rw [hz, map_smul, Finsupp.smul_apply, smul_eq_mul]⟩
  refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
  have hlt : (b.repr y i).natAbs < n ^ (b.repr y i).natAbs := Nat.lt_pow_self (by omega)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hlt

/-- Minkowski's lemma: an element of order prime to `n ≥ 2` that is congruent to the
identity modulo `n` acts trivially on a free module. -/
theorem smul_eq_of_congr [Module.Free ℤ Q] {n m : ℕ} (hn : 2 ≤ n) (hmn : Nat.Coprime m n)
    (g : Γ) (hg : g ^ m = 1) (h : ∀ x : Q, g • x - x ∈ multiples Q n) (x : Q) : g • x = x :=
  sub_eq_zero.mp (eq_zero_of_forall_pow_dvd hn _ fun k =>
    exists_smul_sub_eq_pow_smul (by omega) hmn g hg h k x)

/-- An element of order seven acts trivially on a free module of rank at most four. -/
theorem smul_eq_of_pow_seven [Module.Free ℤ Q] [Module.Finite ℤ Q]
    (hr : Module.finrank ℤ Q ≤ 4) (g : Γ) (hg : g ^ 7 = 1) (x : Q) : g • x = x := by
  refine smul_eq_of_congr (n := 3) (m := 7) (by norm_num) (by norm_num) g hg ?_ x
  let G := Subgroup.zpowers g
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hG : IsPGroup 7 G := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨1, Subtype.ext ?_⟩
    change (g ^ k) ^ 7 ^ 1 = 1
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]
  have hW : ∀ (s : G), ∀ y ∈ multiples Q 3, s • y ∈ multiples Q 3 :=
    fun s y hy => smul_mem_multiples 3 s.1 y hy
  let _ := quotientAction (multiples Q 3) hW
  have hmod := hG.card_modEq_card_fixedPoints (ModN Q 3)
  have hcard : Nat.card (ModN Q 3) = 3 ^ Module.finrank ℤ Q := ModN.natCard_eq Q 3
  let F : AddSubgroup (ModN Q 3) := FixedPoints.addSubgroup G (ModN Q 3)
  have hF : Nat.card (MulAction.fixedPoints G (ModN Q 3)) = Nat.card F := rfl
  have hdvd : Nat.card F ∣ 3 ^ Module.finrank ℤ Q := hcard ▸ AddSubgroup.card_addSubgroup_dvd_card F
  obtain ⟨f, hf, hfcard⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  rw [hF, hfcard, hcard] at hmod
  have hfr : f = Module.finrank ℤ Q := by
    generalize Module.finrank ℤ Q = r at hr hf hmod
    interval_cases r <;> interval_cases f <;> first | rfl | (exfalso; revert hmod; decide)
  have htop : F = ⊤ := (AddSubgroup.card_eq_iff_eq_top F).mp (by rw [hfcard, hcard, hfr])
  intro y
  have hy : (Submodule.Quotient.mk y : ModN Q 3) ∈ F := htop ▸ AddSubgroup.mem_top _
  have hy' := hy ⟨g, Subgroup.mem_zpowers g⟩
  have hy'' : (Submodule.Quotient.mk (g • y) : ModN Q 3) = Submodule.Quotient.mk y := hy'
  exact (Submodule.Quotient.eq _).mp hy''

/-- A finite group without proper subgroups of index at most four acting faithfully on a
lattice of rank at most three, or of rank four with a stable sublattice strictly between
the lattice and its double, is trivial. -/
theorem eq_one_of_faithful [Finite Γ] [Module.Free ℤ Q] [Module.Finite ℤ Q]
    (hfaith : ∀ g : Γ, (∀ x : Q, g • x = x) → g = 1)
    (hne : ∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤)
    (hK : Module.finrank ℤ Q ≤ 3 ∨ (Module.finrank ℤ Q ≤ 4 ∧ ∃ K : Submodule ℤ Q,
      (∀ (g : Γ), ∀ x ∈ K, g • x ∈ K) ∧ multiples Q 2 ≤ K ∧ ¬ K ≤ multiples Q 2 ∧ K ≠ ⊤))
    (g : Γ) : g = 1 := by
  have hr4 : Module.finrank ℤ Q ≤ 4 := by
    rcases hK with h | h
    · omega
    · exact h.1
  have h7 : ¬ 7 ∣ Nat.card Γ := by
    intro hdvd
    let _ := Fintype.ofFinite Γ
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card 7 hdvd
    have hs7 : s ^ 7 = 1 := hs ▸ pow_orderOf_eq_one s
    have hs1 : s = 1 := hfaith s (smul_eq_of_pow_seven hr4 s hs7)
    rw [hs1, orderOf_one] at hs
    omega
  have hW : ∀ (s : Γ), ∀ y ∈ multiples Q 2, s • y ∈ multiples Q 2 :=
    fun s y hy => smul_mem_multiples 2 s y hy
  let _ := quotientAction (multiples Q 2) hW
  have hcard : Nat.card (ModN Q 2) = 2 ^ Module.finrank ℤ Q := ModN.natCard_eq Q 2
  have h2 : ∀ a : ModN Q 2, a + a = 0 := fun a =>
    Submodule.Quotient.induction_on _ a fun z =>
      (Submodule.Quotient.mk_eq_zero _).mpr (mem_multiples.mpr ⟨z, by
        rw [Nat.cast_ofNat, two_smul]⟩)
  have hfour : ∀ (s : Γ) (a : ModN Q 2), s • s • s • s • a = a := by
    rcases hK with h | ⟨_, K, hKs, hK2, hKn, hKt⟩
    · intro s a
      have hc8 : Nat.card (ModN Q 2) ≤ 8 := by
        rw [hcard]
        calc 2 ^ Module.finrank ℤ Q ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h
          _ = 8 := by norm_num
      rw [sq_smul_eq_of_card_le_eight hne h7 h2 hc8, sq_smul_eq_of_card_le_eight hne h7 h2 hc8]
    · have hc16 : Nat.card (ModN Q 2) ≤ 16 := by
        rw [hcard]
        calc 2 ^ Module.finrank ℤ Q ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hr4
          _ = 16 := by norm_num
      let W : Submodule ℤ (ModN Q 2) := K.map (multiples Q 2).mkQ
      have hWs : ∀ (s : Γ), ∀ a ∈ W, s • a ∈ W := by
        rintro s _ ⟨y, hy, rfl⟩
        exact ⟨s • y, hKs s y hy, rfl⟩
      have hbot : W ≠ ⊥ := by
        intro hb
        apply hKn
        intro y hy
        have hmem : (multiples Q 2).mkQ y ∈ W := ⟨y, hy, rfl⟩
        rw [hb, Submodule.mem_bot] at hmem
        exact (Submodule.Quotient.mk_eq_zero _).mp hmem
      have htop : W ≠ ⊤ := by
        intro ht
        apply hKt
        have hsup := (Submodule.map_mkQ_eq_top _ _).mp ht
        rwa [sup_eq_right.mpr hK2] at hsup
      exact pow_four_smul_eq_of_stable hne h7 h2 hc16 W hWs hbot htop
  have hfour' : ∀ (s : Γ) (y : Q), s ^ 4 • y - y ∈ multiples Q 2 := by
    intro s y
    have h := hfour s (Submodule.Quotient.mk y)
    have h' : (Submodule.Quotient.mk (s • s • s • s • y) : ModN Q 2) = Submodule.Quotient.mk y := h
    have h'' := (Submodule.Quotient.eq _).mp h'
    have hpow : s ^ 4 • y = s • s • s • s • y := by
      simp only [pow_succ, pow_zero, one_mul, mul_smul]
    rw [hpow]
    exact h''
  have hp : IsPGroup 2 Γ := by
    intro s
    have ho : orderOf s ≠ 0 := (orderOf_pos s).ne'
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd ho
    refine ⟨k + 2, hfaith _ fun y => ?_⟩
    have hu : (s ^ 2 ^ (k + 2)) ^ m = 1 := by
      rw [← pow_mul, pow_add, mul_right_comm, ← hkm, pow_mul, pow_orderOf_eq_one, one_pow]
    refine smul_eq_of_congr (n := 2) (m := m) le_rfl
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm.not_two_dvd_nat)) _ hu (fun z => ?_) y
    have hrew : s ^ 2 ^ (k + 2) = (s ^ 4) ^ 2 ^ k := by
      rw [← pow_mul, pow_add, mul_comm]; norm_num
    rw [hrew]
    exact pow_smul_sub_mem 2 (s ^ 4) (hfour' s) (2 ^ k) z
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, pow_zero] at hn
    have := (Nat.card_eq_one_iff_unique.mp hn).1
    exact Subsingleton.elim _ _
  · exfalso
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := n - 1)
      (hn ▸ pow_dvd_pow 2 (Nat.sub_le n 1))
    have hmul := H.card_mul_index
    rw [hH, hn] at hmul
    have hidx : H.index = 2 := by
      have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [h2n] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    have htop := hne H (by omega)
    rw [htop, Subgroup.index_top] at hidx
    omega

end Lattice

universe u v

/-- A finite group without proper subgroups of index at most four acts trivially on a
lattice of rank at most three, and on a lattice of rank four having a stable sublattice
that contains the doubled lattice, is not contained in it, and is proper. -/
def SmallLatticeGroupTrivialStatement : Prop :=
  ∀ (Γ : Type u) (Q : Type v) [Group Γ] [Finite Γ] [AddCommGroup Q] [Module.Free ℤ Q]
    [Module.Finite ℤ Q] [DistribMulAction Γ Q],
    (∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤) →
    (Module.finrank ℤ Q ≤ 3 ∨ (Module.finrank ℤ Q ≤ 4 ∧ ∃ K : Submodule ℤ Q,
      (∀ (g : Γ), ∀ x ∈ K, g • x ∈ K) ∧ (∀ x : Q, (2 : ℤ) • x ∈ K) ∧
        (∃ x ∈ K, ∀ z : Q, x ≠ (2 : ℤ) • z) ∧ K ≠ ⊤)) →
    ∀ (g : Γ) (x : Q), g • x = x

theorem smallLatticeGroupTrivial : SmallLatticeGroupTrivialStatement.{u, v} := by
  intro Γ Q _ _ _ _ _ _ hne hK g x
  let ρ : Γ →* (Module.End ℤ Q)ˣ := (DistribMulAction.toModuleEnd ℤ Q).toHomUnits
  have hρ : ∀ (s : Γ) (y : Q), ((ρ s : (Module.End ℤ Q)ˣ) : Module.End ℤ Q) y = s • y :=
    fun s y => rfl
  let Γ' : Subgroup (Module.End ℤ Q)ˣ := ρ.range
  have hsmul : ∀ (s : Γ') (y : Q), s • y = ((s : (Module.End ℤ Q)ˣ) : Module.End ℤ Q) y :=
    fun s y => rfl
  have hfaith : ∀ s : Γ', (∀ y : Q, s • y = y) → s = 1 := fun s hs =>
    Subtype.ext (Units.ext (LinearMap.ext fun y => (hsmul s y).symm.trans (hs y)))
  have hne' : ∀ H : Subgroup Γ', H.index ≤ 4 → H = ⊤ := by
    intro H hH
    have hsurj : Function.Surjective ρ.rangeRestrict := ρ.rangeRestrict_surjective
    have hidx := Subgroup.index_comap_of_surjective H hsurj
    have htop := hne (H.comap ρ.rangeRestrict) (hidx ▸ hH)
    rw [htop, Subgroup.index_top] at hidx
    exact Subgroup.index_eq_one.mp hidx.symm
  have hstab : ∀ (s : Γ') (y : Q), ∃ t : Γ, s • y = t • y := by
    rintro ⟨_, t, rfl⟩ y
    exact ⟨t, rfl⟩
  have hK' : Module.finrank ℤ Q ≤ 3 ∨ (Module.finrank ℤ Q ≤ 4 ∧ ∃ K : Submodule ℤ Q,
      (∀ (s : Γ'), ∀ y ∈ K, s • y ∈ K) ∧ multiples Q 2 ≤ K ∧ ¬ K ≤ multiples Q 2 ∧ K ≠ ⊤) := by
    rcases hK with h | ⟨h4, K, hKs, hK2, ⟨y, hyK, hy⟩, hKt⟩
    · exact Or.inl h
    · refine Or.inr ⟨h4, K, ?_, ?_, ?_, hKt⟩
      · intro s y hy
        obtain ⟨t, ht⟩ := hstab s y
        rw [ht]
        exact hKs t y hy
      · intro y hy
        obtain ⟨z, rfl⟩ := mem_multiples.mp hy
        exact hK2 z
      · intro hle
        obtain ⟨z, hz⟩ := mem_multiples.mp (hle hyK)
        exact hy z hz.symm
  have : Finite Γ' := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have h1 := eq_one_of_faithful hfaith hne' hK' (ρ.rangeRestrict g)
  have h2 : (ρ.rangeRestrict g) • x = x := by rw [h1, one_smul]
  exact h2

end Langlands.LinearAlgebra.SmallLattice
