import Langlands.Stabilization.Local.Weighted.ArthurRhoStatement
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # The leading Laurent exponent of the rank-one orbit vectors -/

open Filter
open scoped Topology

universe u v w x

namespace Langlands.Stabilization.Local.Weighted

namespace ArthurRho

section Laurent

variable {K : Type*} [NontriviallyNormedField K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]

/-- In characteristic zero, `z ^ m - z ^ (-m)` has a simple zero at one for `m ≠ 0`. -/
theorem meromorphicOrderAt_zpow_sub_zpow_neg [CharZero K] {m : ℤ} (hm : m ≠ 0) :
    meromorphicOrderAt (fun z : K => z ^ m - z ^ (-m)) 1 = 1 := by
  have han : AnalyticAt K (fun z : K => z ^ m - z ^ (-m)) 1 :=
    (analyticAt_id.fun_zpow one_ne_zero).sub (analyticAt_id.fun_zpow one_ne_zero)
  have hderiv : deriv (fun z : K => z ^ m - z ^ (-m)) 1 = 2 * (m : K) := by
    have h1 := hasDerivAt_zpow m (1 : K) (Or.inl one_ne_zero)
    have h2 := hasDerivAt_zpow (-m) (1 : K) (Or.inl one_ne_zero)
    rw [(h1.fun_sub h2).deriv]
    push_cast
    simp only [one_zpow, mul_one]
    ring
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
  · rfl
  · simp
  · rw [hderiv]
    exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm)

/-- Clearing the denominator `(z ^ m - z ^ (-m)) ^ k` by an analytic germ `g`
makes `f` meromorphic at one, of order `-k` plus the order of `g`. -/
theorem meromorphicAt_and_order_of_clear [CharZero K] {f g : K → V} {m : ℤ} {k : ℕ}
    (hm : m ≠ 0) (hg : AnalyticAt K g 1)
    (hfg : ∀ᶠ z in 𝓝[≠] (1 : K), (z ^ m - z ^ (-m)) ^ k • f z = g z) :
    MeromorphicAt f 1 ∧
      meromorphicOrderAt f 1 = -((k : ℤ) : WithTop ℤ) + meromorphicOrderAt g 1 := by
  set D : K → K := fun z => z ^ m - z ^ (-m)
  have hDan : AnalyticAt K D 1 :=
    (analyticAt_id.fun_zpow one_ne_zero).sub (analyticAt_id.fun_zpow one_ne_zero)
  have hDord : meromorphicOrderAt D 1 = 1 := meromorphicOrderAt_zpow_sub_zpow_neg hm
  have hDne : ∀ᶠ z in 𝓝[≠] (1 : K), D z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hDan.meromorphicAt).1
      (by rw [hDord]; exact WithTop.coe_ne_top)
  have hh : MeromorphicAt (D ^ k)⁻¹ 1 := (hDan.meromorphicAt.pow k).inv
  have heq : f =ᶠ[𝓝[≠] (1 : K)] (D ^ k)⁻¹ • g := by
    filter_upwards [hfg, hDne] with z hz hz'
    change f z = (D z ^ k)⁻¹ • g z
    rw [← hz, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hz'), one_smul]
  refine ⟨(hh.smul hg.meromorphicAt).congr heq.symm, ?_⟩
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_smul hh hg.meromorphicAt,
    meromorphicOrderAt_inv, meromorphicOrderAt_pow hDan.meromorphicAt, hDord, mul_one]
  rfl

end Laurent

end ArthurRho

/-- Arthur's scalar `rhoArt` is the leading Laurent exponent `k` divided by the
extremal weight pairing, under the leading-term hypothesis of `ArthurRhoLaurent`. -/
theorem arthurRhoLaurent : ArthurRhoLaurent.{u, v, w, x} := by
  intro K _ _ G _ V _ _ E _ _ M N ν Λ φ ω βv u m k c _ hm D f hext hne
  have key : ∀ (t : M) (v : N), MeromorphicAt (f t v) 1 ∧ ArthurRho.poleIndex (f t v) ≤ k ∧
      (c t v ≠ 0 → meromorphicOrderAt (f t v) 1 = ((-(k : ℤ)) : WithTop ℤ)) := by
    intro t v
    obtain ⟨g, hg, hg1, hfg⟩ := hext t v
    obtain ⟨hmer, hord⟩ := ArthurRho.meromorphicAt_and_order_of_clear hm hg hfg
    refine ⟨hmer, ?_, fun hc => ?_⟩
    · unfold ArthurRho.poleIndex
      rw [hord]
      have hnn := hg.meromorphicOrderAt_nonneg
      cases hgo : meromorphicOrderAt g 1 with
      | top => simp
      | coe n =>
        rw [hgo] at hnn
        have hn : 0 ≤ n := by exact_mod_cast hnn
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, WithTop.untop₀_coe,
          Int.toNat_le]
        lia
    · have hg0 : meromorphicOrderAt g 1 = ((0 : ℤ) : WithTop ℤ) :=
        (meromorphicOrderAt_eq_int_iff hg.meromorphicAt).2
          ⟨g, hg, hg1 ▸ hc, Eventually.of_forall fun z => by simp⟩
      rw [hord, hg0, WithTop.coe_zero, add_zero]
  have hmem : k ∈ ArthurRho.poleIndices M N ν Λ φ u := by
    obtain ⟨t, v, hc⟩ := hne
    refine ⟨(t, v), ?_⟩
    change ArthurRho.poleIndex (f t v) = k
    unfold ArthurRho.poleIndex
    rw [(key t v).2.2 hc, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.untop₀_coe, neg_neg,
      Int.toNat_natCast]
  have hgreat : IsGreatest (ArthurRho.poleIndices M N ν Λ φ u) k := by
    refine ⟨hmem, ?_⟩
    rintro _ ⟨⟨t, v⟩, rfl⟩
    exact (key t v).2.1
  refine ⟨key, hgreat, ?_⟩
  unfold rhoArt
  rw [hgreat.csSup_eq]

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.arthurRhoLaurent
