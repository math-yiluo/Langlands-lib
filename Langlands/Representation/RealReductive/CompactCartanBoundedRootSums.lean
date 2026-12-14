import Langlands.Representation.RealReductive.CompactCartanMinimalTensorOccurrence

/-! # Bounded displacements of minimal compact weights -/

noncomputable section

set_option autoImplicit false

open Filter

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

/-- Positive root sums in a closed height sublevel set. -/
def boundedRootSums (Δ : Set (W)) (X₀ : 𝔱) (H : ℝ) : Set (W) :=
  {β | (β X₀).im ≤ H ∧ ∃ l : List (W), (∀ a ∈ l, a ∈ Δ) ∧ β = l.sum}

variable {X₀ : 𝔱}

theorem finite_boundedRootSums (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    (hp : ∀ a ∈ Δ, 0 < (a X₀).im) (H : ℝ) : (R.boundedRootSums Δ X₀ H).Finite := by
  have hfin : Δ.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset
    fun _ h => hd.isRoot R 𝔱 h
  obtain ⟨ε, he, he'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Δ, ε ≤ (a X₀).im := by
    by_cases h : Δ.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image Δ (fun b => (b X₀).im) hfin h
      exact ⟨_, hp a ha, hmin⟩
    exact ⟨1, one_pos, fun a ha => (h ⟨a, ha⟩).elim⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (H / ε)
  replace hn := (div_lt_iff₀ he).mp hn
  induction n generalizing H with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    refine Set.finite_empty.subset ?_
    rintro _ ⟨hle, l, hl, rfl⟩
    suffices h : 0 ≤ (l.sum X₀).im from (hn.not_ge (h.trans hle)).elim
    clear hle
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons, LinearMap.add_apply, Complex.add_im]
      exact add_nonneg (hp a (hl a List.mem_cons_self)).le (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    have htail := ih (H - ε) (by linarith)
    refine (((hfin.prod htail).image (fun p => p.1 + p.2)).insert 0).subset ?_
    rintro _ ⟨hle, l, hl, rfl⟩
    cases l with
    | nil => simp
    | cons a l =>
      have ha := hl a List.mem_cons_self
      rw [List.sum_cons, LinearMap.add_apply, Complex.add_im] at hle
      exact Set.mem_insert_of_mem _ ⟨(a, l.sum), ⟨ha, (show (l.sum X₀).im ≤ H - ε by linarith [he' a ha]),
        l, fun b hb => hl b (List.mem_cons_of_mem _ hb), rfl⟩, (by rw [List.sum_cons])⟩

/-- A nonempty sublevel of a spectrum supported on positive shifts of `b`
contains a weight minimal in the entire spectrum. -/
theorem exists_minimalCompactWeight_of_bound (ht : R.IsCompactCartan 𝔱)
    (hd : R.IsPositiveSystem 𝔱 Δ) (hp : ∀ a ∈ Δ, 0 < (a X₀).im) {H : ℝ} {b : W}
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hs : ∀ ν, R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) d ν ≠ ⊥ →
      ∃ l : List (W), (∀ a ∈ l, a ∈ Δ) ∧ ν = b + l.sum)
    (hne : ∃ ν, R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) d ν ≠ ⊥ ∧
      (ν X₀).im ≤ (b X₀).im + H) :
    ∃ β ∈ R.boundedRootSums Δ X₀ H, R.IsMinimalCompactWeight Δ X₀ (b + β) d := by
  let S := {β ∈ R.boundedRootSums Δ X₀ H |
    R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) d (b + β) ≠ ⊥}
  have hf : S.Finite := (R.finite_boundedRootSums ht hd hp H).subset fun _ h => h.1
  have hex : S.Nonempty := by
    obtain ⟨ν, hν, hv⟩ := hne
    obtain ⟨l, hl, rfl⟩ := hs ν hν
    rw [LinearMap.add_apply, Complex.add_im] at hv
    exact ⟨l.sum, ⟨le_of_add_le_add_left hv, l, hl, rfl⟩, hν⟩
  obtain ⟨β, hβ, hm⟩ := Set.exists_min_image S (fun a => (a X₀).im) hf hex
  refine ⟨β, hβ.1, hβ.2, ?_⟩
  intro ν hν
  obtain ⟨l, hl, rfl⟩ := hs ν hν
  simp only [LinearMap.add_apply, Complex.add_im, add_le_add_iff_left]
  by_cases h : (l.sum X₀).im ≤ H
  · exact hm _ ⟨⟨h, l, hl, rfl⟩, hν⟩
  exact hβ.1.1.trans (le_of_not_ge h)

/-- Along a strictly dominant integral ray, every positive root displacement
of bounded height gives a compact dominant integral weight for all large indices. -/
theorem eventually_dominant_boundedRootSums (ht : R.IsCompactCartan 𝔱)
    (hd : R.IsPositiveSystem 𝔱 Δ) (hp : ∀ a ∈ Δ, 0 < (a X₀).im) (H : ℝ)
    {lam δ : W} (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hdint : R.IsAnalyticallyIntegral 𝔱 δ) (hdpos : R.IsStrictlyDominant 𝔱 Δ δ) :
    ∀ᶠ n : ℕ in atTop, ∀ β ∈ R.boundedRootSums Δ X₀ H,
      R.IsCompactCartanDominantIntegralWeight 𝔱 Δ
        (R.compactCartanLowestKTypeWeight Δ (lam + n • δ) + β) := by
  refine (eventually_all_finite (R.finite_boundedRootSums ht hd hp H)).mpr ?_
  intro β hβ
  let ν := R.compactCartanLowestKTypeWeight Δ lam + β
  have hν : R.IsAnalyticallyIntegral 𝔱 ν := by
    have hb : R.IsAnalyticallyIntegral 𝔱 β := by
      obtain ⟨l, hl, rfl⟩ := hβ.2
      exact list_sum_mem fun a ha => (show a ∈ R.analyticallyIntegralForms 𝔱 from
        R.isAnalyticallyIntegral_of_isRoot ht (hd.isRoot R 𝔱 (hl a ha)))
    have he : ν = lam - rho Δ + 2 • rho Δ - 2 • rho (R.compactPositiveRoots Δ) + β := by
      dsimp only [ν, compactCartanLowestKTypeWeight]
      abel
    rw [he]
    exact (R.analyticallyIntegralForms 𝔱).add_mem ((R.analyticallyIntegralForms 𝔱).sub_mem
      ((R.analyticallyIntegralForms 𝔱).add_mem hint (R.isAnalyticallyIntegral_two_rho ht hd))
      (R.isAnalyticallyIntegral_two_compactRho ht hd)) hb
  have hfin : Δ.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset
    fun _ h => hd.isRoot R 𝔱 h
  have hall : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Δ, 0 ≤ R.rootPairing 𝔱 (ν + n • δ) a := by
    refine (eventually_all_finite hfin).mpr fun a ha => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-R.rootPairing 𝔱 ν a / R.rootPairing 𝔱 δ a)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt := (div_lt_iff₀ (hdpos a ha)).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [← R.rootPairingLeft_apply, map_add, map_nsmul, nsmul_eq_mul,
      R.rootPairingLeft_apply, R.rootPairingLeft_apply]
    linarith
  filter_upwards [hall] with n hn
  have he : R.compactCartanLowestKTypeWeight Δ (lam + n • δ) + β = ν + n • δ := by
    dsimp only [ν, compactCartanLowestKTypeWeight]
    abel
  rw [he]
  exact ⟨fun a ha => hn a ha.1, (R.analyticallyIntegralForms 𝔱).add_mem hν
    ((R.analyticallyIntegralForms 𝔱).nsmul_mem hdint n)⟩

end Langlands.RealReductive.RealReductiveGroup
