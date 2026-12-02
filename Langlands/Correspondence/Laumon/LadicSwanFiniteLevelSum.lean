import Langlands.Correspondence.Laumon.SlopesFiniteLevel

/-!
# Laumon's Swan conductor as a sum over the lower ramification groups of a finite level

Let `K` be a nonarchimedean local field with separable closure `Ω`, `P` its wild inertia and
`L` a finite Galois subextension. For a group `H` mapped to `Gal(Ω/K)` by `f` with `P ≤ f(H)`
and a finite-dimensional ℓ-adic representation `V` of `H` on which wild inertia acts through
`Gal(L/K)`, Laumon's Swan conductor `s(V) = Σ_λ λ dim V_λ` (Laumon 1987, (2.1.2.5)) is the
Swan conductor of the finite level, the weighted sum of Serre, *Local Fields*, VI §2,
Proposition 2 and Corollary 1' for the Artin conductor with its term `j = 0` removed:

`s(V) = Σ_{j ≥ 1} (|G_j| / |G_0|) (dim V − dim V^{f⁻¹ P_j})`,

where `G_j` are the lower ramification groups of `Gal(L/K)` and
`P_j = P ∩ res_L⁻¹ (G_j)` (`finiteLevelLowerGroup`). The slope summand at `φ(n)`, `n ≥ 1`,
is `V^{f⁻¹ P_{n+1}} ∩ I(f⁻¹ P_n)` of dimension `dim V^{f⁻¹ P_{n+1}} − dim V^{f⁻¹ P_n}`, the
other summands of positive slope vanish, and Abel summation with
`φ(n) = Σ_{1 ≤ i ≤ n} |G_i| / |G_0|` gives the formula.
-/

noncomputable section

universe uK uΩ uH uV

open Module ValuativeRel Representation
open Langlands.Ramification.Local
open Langlands.FiniteImageSplitting

namespace Langlands.Henniart.Laumon

section Arithmetic

/-- Abel summation: `Σ_{1 ≤ n < M} (Σ_{1 ≤ i ≤ n} w i) (d (n + 1) − d n)` equals
`Σ_{1 ≤ j < M} w j (d M − d j)`. -/
theorem sum_Ico_partialSum_mul_sub (w d : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 M, (∑ i ∈ Finset.Ico 1 (n + 1), w i) * (d (n + 1) - d n) =
      ∑ j ∈ Finset.Ico 1 M, w j * (d M - d j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    have h1 : ∑ n ∈ Finset.Ico 1 (M + 1),
        (∑ i ∈ Finset.Ico 1 (n + 1), w i) * (d (n + 1) - d n) =
        ∑ n ∈ Finset.Ico 1 M, (∑ i ∈ Finset.Ico 1 (n + 1), w i) * (d (n + 1) - d n) +
          (∑ i ∈ Finset.Ico 1 (M + 1), w i) * (d (M + 1) - d M) :=
      Finset.sum_Ico_succ_top hM _
    have h2 : ∑ j ∈ Finset.Ico 1 (M + 1), w j * (d (M + 1) - d j) =
        ∑ j ∈ Finset.Ico 1 M, w j * (d (M + 1) - d j) + w M * (d (M + 1) - d M) :=
      Finset.sum_Ico_succ_top hM _
    have h3 : ∑ i ∈ Finset.Ico 1 (M + 1), w i = ∑ i ∈ Finset.Ico 1 M, w i + w M :=
      Finset.sum_Ico_succ_top hM _
    have h4 : ∑ j ∈ Finset.Ico 1 M, w j * (d (M + 1) - d j) =
        ∑ j ∈ Finset.Ico 1 M, w j * (d M - d j) +
          (∑ j ∈ Finset.Ico 1 M, w j) * (d (M + 1) - d M) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3, ih, h4]
    ring

end Arithmetic

end Langlands.Henniart.Laumon

namespace Langlands.Ramification.Local

section LowerGroups

variable {K₀ L : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [Field L]
  [Algebra K₀ L] (T : LocalField.TopologicalData K₀ L) (K : Type*) [Field K] [Algebra K₀ K]
  [Algebra K L] [IsScalarTower K₀ K L]

/-- At a natural index the integer-indexed lower group is the lower group. -/
theorem lowerRamificationGroupInt_natCast (n : ℕ) :
    lowerRamificationGroupInt T K n = lowerRamificationGroup T K n := by
  let := integerAction T K
  simp [lowerRamificationGroupInt, lowerRamificationGroup, Ramification.lowerGroupInt]

/-- At a negative index the integer-indexed lower group is the whole group. -/
theorem lowerRamificationGroupInt_of_neg {j : ℤ} (hj : j < 0) :
    lowerRamificationGroupInt T K j = ⊤ := by
  let := integerAction T K
  simp [lowerRamificationGroupInt, Ramification.lowerGroupInt, hj]

variable [FiniteDimensional K₀ L]

/-- The Herbrand function at a natural number `n` is `Σ_{1 ≤ i ≤ n} |G_i| / |G_0|`. -/
theorem herbrandPhi_natCast_eq_sum_Ico (n : ℕ) :
    herbrandPhi T K n = ∑ i ∈ Finset.Ico 1 (n + 1),
      (lowerGroupOrder T K i : ℝ) / lowerGroupOrder T K 0 := by
  rw [herbrandPhi_floor T K (Nat.cast_nonneg n), Nat.floor_natCast, sub_self, zero_mul,
    add_zero, Finset.sum_div, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm 1 i]

end LowerGroups

end Langlands.Ramification.Local

namespace Langlands.Henniart.Laumon

section Summands

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {L : FiniteGaloisIntermediateField K Ω}
  {H : Type uH} [Group H] {f : H →* (Ω ≃ₐ[K] Ω)} {ℓ : ℕ} [Fact ℓ.Prime]
  {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}

/-- The finite-level slope summand at `φ(n)`, `n ≥ 1`, is `V^{f⁻¹ P_{n+1}} ∩ I(f⁻¹ P_n)`. -/
theorem finiteSlopeSummand_herbrandPhi {n : ℕ} (hn : n ≠ 0) :
    finiteSlopeSummand f L A (herbrandPhi (localTopologicalData K L) K n) =
      fixedVectors A.representation ((finiteLevelLowerGroup K Ω L ((n : ℤ) + 1)).comap f) ⊓
        Coinvariants.ker (A.representation.comp
          ((finiteLevelLowerGroup K Ω L n).comap f).subtype) := by
  have hpos : 0 < herbrandPhi (localTopologicalData K L) K n :=
    herbrandPhi_pos _ K (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hφ : herbrandPhi (localTopologicalData K L) K (n : ℝ) =
      herbrandPhi (localTopologicalData K L) K ((n : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
  simp only [finiteSlopeSummand, hpos.ne', ↓reduceIte, hpos]
  rw [iSup_finiteLevelUpperGroup_gt, finiteLevelUpperGroup_eq, hφ, herbrandPsi_herbrandPhi,
    Int.floor_intCast, Int.ceil_intCast]

variable (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
  absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1)
include hL

/-- `V = V^{f⁻¹ P_j} ⊕ I(f⁻¹ P_j)`. -/
theorem isCompl_finiteLevelLowerGroup (j : ℤ) :
    IsCompl (fixedVectors A.representation ((finiteLevelLowerGroup K Ω L j).comap f))
      (Coinvariants.ker (A.representation.comp
        ((finiteLevelLowerGroup K Ω L j).comap f).subtype)) :=
  isCompl_fixedVectors_coinvariantsKer
    (finite_image_comap_of_le_localWildInertia hL (finiteLevelLowerGroup_le j))

/-- The finite-level slope summand at a positive slope that is not a value `φ(n)`, `n ∈ ℕ`,
is zero. -/
theorem finiteSlopeSummand_eq_bot_of_forall_ne {x : ℝ} (hx0 : 0 < x)
    (hx : ∀ n : ℕ, herbrandPhi (localTopologicalData K L) K n ≠ x) :
    finiteSlopeSummand f L A x = ⊥ := by
  unfold finiteSlopeSummand
  simp only [hx0.ne', hx0, ↓reduceIte]
  set t := herbrandPsi (localTopologicalData K L) K x
  have ht : 0 < t := by
    simpa using herbrandPsi_strictMono (localTopologicalData K L) K hx0
  rw [iSup_finiteLevelUpperGroup_gt, finiteLevelUpperGroup_eq]
  by_cases hc : ⌈t⌉ = ⌊t⌋ + 1
  · rw [hc]
    exact (isCompl_finiteLevelLowerGroup hL _).inf_eq_bot
  · exfalso
    have hle : ⌈t⌉ ≤ ⌊t⌋ := by
      have := Int.ceil_le_floor_add_one t
      omega
    have htf : t = (⌊t⌋ : ℝ) :=
      le_antisymm ((Int.le_ceil t).trans (by exact_mod_cast hle)) (Int.floor_le t)
    have hfl : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 ht.le
    refine hx ⌊t⌋.toNat ?_
    have hcast : ((⌊t⌋.toNat : ℕ) : ℝ) = t := by
      have h1 : ((⌊t⌋.toNat : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl
      rw [h1, ← htf]
    rw [hcast, herbrandPhi_herbrandPsi]

/-- The dimension of the slope summand at `φ(n)`, `n ≥ 1`, is
`dim V^{f⁻¹ P_{n+1}} − dim V^{f⁻¹ P_n}`. -/
theorem finrank_finiteSlopeSummand_herbrandPhi_add {n : ℕ} (hn : n ≠ 0) :
    finrank (PadicAlgCl ℓ)
        (finiteSlopeSummand f L A (herbrandPhi (localTopologicalData K L) K n)) +
      finrank (PadicAlgCl ℓ)
        (fixedVectors A.representation ((finiteLevelLowerGroup K Ω L n).comap f)) =
      finrank (PadicAlgCl ℓ)
        (fixedVectors A.representation ((finiteLevelLowerGroup K Ω L ((n : ℤ) + 1)).comap f)) := by
  rw [finiteSlopeSummand_herbrandPhi hn]
  set C := fixedVectors A.representation ((finiteLevelLowerGroup K Ω L ((n : ℤ) + 1)).comap f)
  set F := fixedVectors A.representation ((finiteLevelLowerGroup K Ω L n).comap f)
  set I := Coinvariants.ker (A.representation.comp
    ((finiteLevelLowerGroup K Ω L n).comap f).subtype)
  have hcompl : IsCompl F I := isCompl_finiteLevelLowerGroup hL n
  have hFC : F ≤ C := fixedVectors_antitone
    (Subgroup.comap_mono (finiteLevelLowerGroup_antitone (by omega)))
  have hsup : F ⊔ C ⊓ I = C := by
    rw [inf_comm, ← sup_inf_assoc_of_le I hFC, hcompl.sup_eq_top, top_inf_eq]
  have hinf : F ⊓ (C ⊓ I) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left F inf_le_right).trans hcompl.inf_eq_bot.le)
  have h := Submodule.finrank_sup_add_finrank_inf_eq F (C ⊓ I)
  rw [hsup, hinf, finrank_bot, add_zero] at h
  rw [h, add_comm]

/-- Above a level `N` with `G_N = 1`, the subgroups `f⁻¹ P_j` act trivially. -/
theorem fixedVectors_finiteLevelLowerGroup_eq_top {N : ℕ}
    (hN : lowerRamificationGroup (localTopologicalData K L) K N = ⊥) {j : ℤ} (hj : (N : ℤ) ≤ j) :
    fixedVectors A.representation ((finiteLevelLowerGroup K Ω L j).comap f) = ⊤ := by
  rw [fixedVectors_eq_top_iff]
  intro h hh
  refine hL h hh.1 ?_
  have h2 : (absoluteFiniteRestriction K Ω L).toMonoidHom (f h) ∈
      lowerRamificationGroupInt (localTopologicalData K L) K j := hh.2
  have hbot : lowerRamificationGroupInt (localTopologicalData K L) K j = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← hN, ← lowerRamificationGroupInt_natCast]
    exact lowerRamificationGroupInt_antitone _ K hj
  rw [hbot, Subgroup.mem_bot] at h2
  exact h2

omit hL in
/-- **Laumon's Swan conductor at a finite level.** If `f(H)` contains wild inertia, wild
inertia acts on `A` through `Gal(L/K)`, and `G_N = 1` for the lower ramification groups
`G_j` of `Gal(L/K)`, then
`s(A) = Σ_{1 ≤ j < N} (|G_j| / |G_0|) (dim A − dim A^{f⁻¹ P_j})`. -/
theorem ladicSwan_eq_sum_finiteLevelLowerGroup (hP : localWildInertia K Ω ≤ f.range)
    (hL : ∀ h : H, f h ∈ localWildInertia K Ω →
      absoluteFiniteRestriction K Ω L (f h) = 1 → A.representation h = 1)
    {N : ℕ} (hN : lowerRamificationGroup (localTopologicalData K L) K N = ⊥) :
    ladicSwan f A = ∑ j ∈ Finset.Ico 1 N,
      (lowerGroupOrder (localTopologicalData K L) K j : ℝ) /
          lowerGroupOrder (localTopologicalData K L) K 0 *
        ((finrank (PadicAlgCl ℓ) A : ℝ) -
          finrank (PadicAlgCl ℓ)
            (fixedVectors A.representation ((finiteLevelLowerGroup K Ω L j).comap f))) := by
  classical
  let g : ℕ → ℝ := fun n => herbrandPhi (localTopologicalData K L) K n
  have hg : Function.Injective g := fun a b hab =>
    Nat.cast_injective ((herbrandPhi_strictMono (localTopologicalData K L) K).injective hab)
  let d : ℕ → ℝ := fun n => finrank (PadicAlgCl ℓ)
    (fixedVectors A.representation ((finiteLevelLowerGroup K Ω L n).comap f))
  have hdN : ∀ n, N ≤ n → d n = finrank (PadicAlgCl ℓ) A := by
    intro n hn
    simp only [d]
    rw [fixedVectors_finiteLevelLowerGroup_eq_top hL hN (by exact_mod_cast hn), finrank_top]
  have hdim : ∀ n, n ≠ 0 →
      (finrank (PadicAlgCl ℓ) (finiteSlopeSummand f L A (g n)) : ℝ) = d (n + 1) - d n := by
    intro n hn
    have h := finrank_finiteSlopeSummand_herbrandPhi_add hL (f := f) (A := A) hn
    simp only [d, g]
    push_cast
    rw [← h]
    push_cast
    ring
  let F : ℝ → ℝ := fun μ => μ * (finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)
  have hF : ∀ μ, F μ = μ * (finrank (PadicAlgCl ℓ) (finiteSlopeSummand f L A μ) : ℝ) := by
    intro μ
    simp only [F]
    rw [finiteSlopeSummand_eq_slopeSummand hP hL μ]
  have hsupp : Function.support F ⊆ ↑((Finset.Ico 1 N).image g) := by
    intro μ hμ
    rw [Function.mem_support, hF] at hμ
    have hμ0 : μ ≠ 0 := left_ne_zero_of_mul hμ
    have hne : finiteSlopeSummand f L A μ ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot, Nat.cast_zero, mul_zero] at hμ
      exact hμ rfl
    have hμpos : 0 < μ := by
      by_contra hneg
      apply hne
      unfold finiteSlopeSummand
      simp only [hμ0, hneg, ↓reduceIte]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, g n = μ := by
      by_contra hall
      simp only [not_exists] at hall
      exact hne (finiteSlopeSummand_eq_bot_of_forall_ne hL hμpos hall)
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [g] at hμ0
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
    refine ⟨n, ⟨Nat.pos_of_ne_zero hn0, ?_⟩, rfl⟩
    by_contra hNn
    replace hNn := not_lt.mp hNn
    rw [hdim n hn0, hdN n hNn, hdN (n + 1) (by omega), sub_self, mul_zero] at hμ
    exact hμ rfl
  have hswan : ladicSwan f A = ∑ n ∈ Finset.Ico 1 N, g n * (d (n + 1) - d n) := by
    unfold ladicSwan
    change ∑ᶠ μ, F μ = _
    rw [finsum_eq_sum_of_support_subset F hsupp, Finset.sum_image fun a _ b _ hab => hg hab]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hF, hdim n (by have := (Finset.mem_Ico.mp hn).1; omega)]
  rw [hswan]
  have habel := sum_Ico_partialSum_mul_sub
    (fun i => (lowerGroupOrder (localTopologicalData K L) K i : ℝ) /
      lowerGroupOrder (localTopologicalData K L) K 0) d N
  simp only [← herbrandPhi_natCast_eq_sum_Ico] at habel
  rw [habel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hdN N le_rfl]

end Summands

end Langlands.Henniart.Laumon
