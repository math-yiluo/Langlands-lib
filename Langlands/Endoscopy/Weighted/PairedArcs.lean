import Langlands.Endoscopy.Weighted.ScaledArc
import Langlands.Endoscopy.Weighted.InducedArc

/-! # Simultaneous admissible sequences under norm and doubled norm -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open LogGerm

universe t
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I J : Type} [Fintype I] [Fintype J]
  {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)} {D : J → I → ℤ}

/-- Two sequences admissible for the respective error estimates, matched
at every index by the given map of split tori. -/
structure LogGerm.PairedArcs (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) (S' : Finset (J → ℤ))
    (D : J → I → ℤ) where
  source : ShiftArc F S
  target : ShiftArc F S'
  map : ∀ n, torusMap D (source.a n) = target.a n

/-- At most three nonzero roots closed under negation fit into a single
opposite pair, so even nonprimitive characters present no obstruction. -/
theorem LogGerm.LogLine.of_opposites {p : ℕ} [Fact p.Prime]
    (h0 : 0 ∉ S) (hs : ∀ α ∈ S, -α ∈ S) (hc : S.card ≤ 3) : Nonempty (LogLine p S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨α, hα⟩
  · exact ⟨0, 1, one_ne_zero, by simp⟩
  have hn (β) (hβ : β ∈ S) : β ≠ -β := fun e => h0 ((neg_eq_self.mp e.symm) ▸ hβ)
  have hpair (β) (hβ : β ∈ S) : β = α ∨ β = -α := by
    by_contra! h
    exact hc.not_gt (Finset.three_lt_card.mpr ⟨β, hβ, -β, hs _ hβ, α, hα, -α, hs _ hα,
      hn _ hβ, h.1, h.2, mt neg_eq_iff_eq_neg.mp h.2, mt neg_inj.mp h.1, hn _ hα⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show α ≠ 0 from fun h => h0 (h ▸ hα))
  have hu : ¬ (p : ℤ) ∣ 1 := by
    rw [Int.natCast_dvd, Int.natAbs_one]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_one (Fact.out : p.Prime).one_lt
  refine ⟨Pi.single i 1, α i, hi, fun β hβ => ?_⟩
  rcases hpair β hβ with rfl | rfl
  · exact ⟨1, hu, by simp [Pi.single_apply]⟩
  · exact ⟨-1, by simpa using hu, by simp [Pi.single_apply]⟩

namespace Unramified.RestrictedCharacters
variable (R : RestrictedCharacters S S' D)

/-- The small-prime case uses only the cardinal bound and symmetry. -/
theorem exists_line {p : ℕ} [Fact p.Prime] (hc : Fintype.card R.B + 1 < p)
    (hs : 5 < p ∨ ∀ α ∈ S, -α ∈ S) : Nonempty (LogLine p S) := by
  classical
  have hcard : S.card ≤ Fintype.card R.B := by
    conv_lhs => rw [R.source]
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans (by simp))
  by_cases hp : 5 < p
  · exact R.smallRootCoordinates.exists_logLine hp (by omega)
  exact LogLine.of_opposites (by rw [R.source]; simp) (hs.resolve_left hp) (by omega)

/-- The two orbit factors are units whenever a root occurs. If `p = 2`,
the dimension bound forces the absolute root set to be empty. -/
theorem norm_factor {p : ℕ} [Fact p.Prime] (hc : Fintype.card R.B + 1 < p)
    {α : J → ℤ} (ha : α ∈ S') :
    ∃ β ∈ S, ∃ m : ℕ, ¬ p ∣ m ∧ pullChar D α = m • β := by
  classical
  obtain ⟨b, hb⟩ := R.norms α ha
  rw [restrictedNorm_eq R.θ R.r R.invariant] at hb
  have hn : 0 < Function.minimalPeriod R.θ b :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mpr (R.θ.injective.mem_periodicPts b)
  have hle : Function.minimalPeriod R.θ b ≤ Fintype.card R.B := Function.minimalPeriod_le_card
  have hu := Nat.not_dvd_of_pos_of_lt hn (show Function.minimalPeriod R.θ b < p by omega)
  have hmem : R.r b ∈ S := by
    simp only [R.source, Finset.mem_erase]
    refine ⟨fun he => ?_, Finset.mem_image_of_mem R.r (Finset.mem_univ _)⟩
    have hz : pullChar D α = 0 := by simpa [he] using hb
    have hre : pullReal D (fun j => (α j : ℝ)) = pullReal D 0 := by
      rw [map_zero]
      funext i
      change ∑ j, (D j i : ℝ) * (α j : ℝ) = 0
      have hi : ∑ j, D j i * α j = 0 := congrFun hz i
      exact_mod_cast hi
    have hα : α = 0 := funext fun j => Int.cast_injective (α := ℝ)
      (by simpa using congrFun (R.pullReal_injective hre) j)
    exact R.target (hα ▸ ha)
  refine ⟨R.r b, hmem, ?_⟩
  rcases hb with h | h
  · exact ⟨_, hu, h⟩
  · refine ⟨2 * Function.minimalPeriod R.θ b, ?_, by rw [mul_smul, h]⟩
    exact mt (Fact.out : p.Prime).dvd_mul.mp
      (not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega), hu⟩)

/-- Push forward a direction while retaining its common multiplier. -/
def pushLine {p : ℕ} [Fact p.Prime] (hc : Fintype.card R.B + 1 < p)
    (L : LogLine p S) : LogLine p S' where
  w j := ∑ i, D j i * L.w i
  d := L.d
  ne := L.ne
  factor := by
    intro α ha
    obtain ⟨β, hb, m, hm, he⟩ := R.norm_factor hc ha
    obtain ⟨n, hn, he'⟩ := L.factor β hb
    refine ⟨(m : ℤ) * n, ?_, ?_⟩
    · rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
      exact mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨hm, mt Int.natCast_dvd.mpr hn⟩)
    calc
      _ = ∑ i, pullChar D α i * L.w i := by
        simp only [pullChar, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = m * (∑ i, β i * L.w i) := by
        simp only [he, Pi.smul_apply, nsmul_eq_mul, mul_assoc, Finset.mul_sum]
      _ = _ := by rw [he', mul_left_comm]

/-- For symmetric source arrangements the cardinal bound suffices.
There is no coordinate bound on target roots. -/
def pairedArcs [CharZero F] (hc : Fintype.card R.B + 1 < residueChar F)
    (hs : 5 < residueChar F ∨ ∀ α ∈ S, -α ∈ S) : PairedArcs F S S' D :=
  let L := Classical.choice (R.exists_line hc hs)
  { source := L.scaledArc
    target := (R.pushLine hc L).scaledArc
    map := L.map_scaledArc D _ rfl (fun _ => rfl) }

end Unramified.RestrictedCharacters
end Langlands.Endoscopy.Weighted
