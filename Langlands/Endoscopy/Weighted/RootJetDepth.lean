import Langlands.Endoscopy.Weighted.LeviInvariantJet
import Langlands.Endoscopy.Weighted.ToralCentralizersProof

/-! # Weyl twists detected above the largest root valuation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Filter

variable {D : BasedDatum} {K : Type*} [Field K]

/-- The depth exceeds every ambient root valuation. -/
def RootJetDepth (v : AddValuation K (WithTop ℝ)) (X : ToralPoint D K) (n : ℕ) : Prop :=
  ∀ i, v (X (D.datum.root i)) < ((n : ℝ) : WithTop ℝ)

namespace RootJetDepth
variable {v : AddValuation K (WithTop ℝ)} {X Y : ToralPoint D K} {n : ℕ}

theorem eventually (v : AddValuation K (WithTop ℝ)) (h : ToralRegular X) :
    ∀ᶠ n in atTop, RootJetDepth v X n := by
  unfold RootJetDepth
  apply eventually_all.mpr
  intro i
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (h i))
  obtain ⟨n, hn⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← hr, WithTop.coe_lt_coe]
  exact lt_of_lt_of_le hn (Nat.cast_le.mpr hm)

theorem root_eq (h : RootJetDepth v X n)
    (hc : ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Y χ - X χ)) (i : D.I) :
    v (Y (D.datum.root i)) = v (X (D.datum.root i)) :=
  v.map_eq_of_lt_sub ((h i).trans_le (hc _))

theorem regular (h : RootJetDepth v X n)
    (hc : ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Y χ - X χ)) : ToralRegular Y := by
  intro i
  apply v.ne_top_iff.mp
  rw [h.root_eq hc]
  exact ((h i).trans_le le_top).ne

theorem weyl_orders (k : Type*) [Field k] [Finite k] [Algebra k K]
    (hW : IsUnit (Nat.card D.datum.weylGroup : K)) (d : ℕ)
    (hd : d ∣ Nat.card D.datum.weylGroup) : v (d : K) = 0 := by
  have hu : IsUnit (d : K) := isUnit_of_dvd_unit (map_dvd (Nat.castRingHom K) hd) hW
  rw [← map_natCast (algebraMap k K)]
  apply LeviInvariantJet.constant
  intro he
  exact hu.ne_zero (by simpa using congrArg (algebraMap k K) he)

/-- Any nonidentity Weyl element moves some character value by more than the allowed error. -/
theorem free (h : RootJetDepth v X n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → v (d : K) = 0)
    {S : Set D.I} {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S)
    (hc : ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (X (w χ) - X χ)) : w = 1 := by
  have hm := leviWeyl_le S hw
  rw [leviWeyl_univ] at hm
  obtain ⟨g, rfl⟩ := hm
  by_cases hg : g = 1
  · rw [hg, map_one]
  obtain ⟨i, hi⟩ := Langlands.Ngo.exists_root_sum_pow_smul_eq_zero D.datum g hg
  have hp (m : ℕ) (χ : D.X) : ((n : ℝ) : WithTop ℝ) ≤ v (X (g ^ m • χ) - X χ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, ← sub_add_sub_cancel _ (X (g ^ m • χ))]
      exact v.map_le_add (hc _) ih
  have hs := v.map_le_sum (s := Finset.range (orderOf g))
    (fun m _ => hp m (D.datum.root i))
  rw [Finset.sum_sub_distrib, ← map_sum, hi, map_zero, zero_sub, v.map_neg,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, v.map_mul,
    hv _ (orderOf_dvd_natCard g), zero_add] at hs
  exact ((h i).not_ge hs).elim

/-- There is at most one point in an orbit within the given radius of `X`. -/
theorem unique (h : RootJetDepth v X n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → v (d : K) = 0)
    {S : Set D.I} {Z : ToralPoint D K} (he : toralOrbit S Y = toralOrbit S Z)
    (hy : ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Y χ - X χ))
    (hz : ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Z χ - X χ)) : Y = Z := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp he
  have hw' : w⁻¹ = 1 := by
    apply h.free hv (S := S) (inv_mem hw)
    intro χ
    rw [← sub_add_sub_cancel _ (Y (w⁻¹ χ))]
    apply v.map_le_add _ (hz χ)
    rw [v.map_sub_swap]
    exact hy _
  rw [inv_eq_one.mp hw', weylPoint_one]

/-- Nearby toral vectors have the same Weyl correction to an isometric change of values. -/
theorem twist (h : RootJetDepth v X n)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → v (d : K) = 0)
    (hc : ∀ χ, ((n : ℝ) : WithTop ℝ) ≤ v (Y χ - X χ))
    {S : Set D.I} {a b : D.X ≃ₗ[ℤ] D.X} (ha : a ∈ leviWeyl D S) (hb : b ∈ leviWeyl D S)
    (r : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (hs : ∀ x, v (s x) = v x)
    (hx : ∀ χ, X ((a * r) χ) = s (X χ)) (hy : ∀ χ, Y ((b * r) χ) = s (Y χ)) : a = b := by
  apply mul_inv_eq_one.mp
  apply h.free hv (S := S) (mul_mem ha (inv_mem hb))
  intro χ
  obtain ⟨z, rfl⟩ := (b * r).surjective χ
  rw [← LinearEquiv.mul_apply, ← mul_assoc, mul_assoc a b⁻¹ b, inv_mul_cancel, mul_one,
    hx, ← sub_add_sub_cancel _ (Y ((b * r) z))]
  apply v.map_le_add _ (hc _)
  rw [hy, ← map_sub, hs, v.map_sub_swap]
  exact hc _

end RootJetDepth
end Langlands.Endoscopy.Weighted
