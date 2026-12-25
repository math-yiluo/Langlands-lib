import Langlands.Stabilization.Ordinary.Local.GermCancellation

/-! # Reduction to the two Shalika sums in Arthur III §3 -/

open Filter

set_option autoImplicit false

universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

/-- The difference sum on the stable fibre reduces to the rational fibre at `m`. -/
theorem ordinaryGermCancellation : OrdinaryGermCancellationStatement.{u,v,w} := by
  intro X F L _ m a hma R _ rational central ell g gE c cE
    hproper hsupp hmid htop hdesc hell hpar
  have hoff : ∀ᶠ x in F, ∀ l, l ≠ m → ∀ r,
      gE l r x * cE l r - g l r x * c l r = 0 := by
    refine eventually_all.mpr fun l => ?_
    by_cases hl : l = m
    · exact Eventually.of_forall fun _ h => (h hl).elim
    suffices ∀ᶠ x in F, ∀ r, gE l r x * cE l r - g l r x * c l r = 0 from
      this.mono fun _ hx _ => hx
    refine eventually_all.mpr fun r => ?_
    by_cases ha : l = a
    · subst l
      by_cases h : central ∧ r ∉ ell
      · exact Eventually.of_forall fun _ => by rw [htop, hpar h.1 r h.2, mul_zero, mul_zero, sub_zero]
      have heq : gE a r =ᶠ[F] g a r := by
        by_cases hz : central
        · exact hell hz r (by by_contra hr; exact h ⟨hz, hr⟩)
        exact hdesc hz r
      exact heq.mono fun _ hx => by rw [hx, htop, sub_self]
    exact (hproper l ha r).mono fun _ hx => by rw [hx, hmid l hl ha, sub_self]
  have hm : ∀ᶠ x in F, ∀ r, gE m r x = g m r x :=
    eventually_all.mpr (hproper m hma)
  have hr : ∀ᶠ x in F, ∀ r, r ∉ rational → g m r x = 0 := by
    refine eventually_all.mpr fun r => ?_
    by_cases h : r ∈ rational
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (hsupp r h).mono fun _ hx _ => hx
  filter_upwards [hoff, hm, hr] with x hx hm' hr'
  rw [Finset.sum_eq_single m]
  · simp only [hm', ← mul_sub]
    exact (Finset.sum_subset (Finset.subset_univ rational) (fun r _ h => by
      rw [hr' r h, zero_mul])).symm
  · exact fun l _ hl => Finset.sum_eq_zero fun r _ => hx l hl r
  · simp

/-- The top sum disappears, and stability or vanishing removes every proper
Levi term except the single datum above `m`. -/
theorem stableGermCancellation : StableGermCancellationStatement.{u,v,w,z} := by
  intro X F D _ central maximal unstable ell stable h t L _ m E _ e₀ principal
    weight S _ k s hmax hdesc hell hpar hstable hinc hvan hstab hsing hone
  have htop : ∀ᶠ x in F, ∀ d, h d x * t d = 0 := by
    refine eventually_all.mpr fun d => ?_
    by_cases hs : maximal ∧ d ∈ stable
    · exact Eventually.of_forall fun _ => by rw [hstable (hmax hs.1) d hs.2, mul_zero]
    by_cases hz : central
    · by_cases he : d ∈ ell
      · exact (hell hz d he hs).mono fun x hx => by rw [show h d x = 0 from hx, zero_mul]
      exact Eventually.of_forall fun _ => by rw [hpar hz d he, mul_zero]
    exact (hdesc hz d hs).mono fun x hx => by rw [show h d x = 0 from hx, zero_mul]
  have hoff (l : L) (hl : l ≠ m) (e : E l) : ∀ r, s l e r = 0 := by
    by_cases he : principal l e
    · exact hstab l hl e he (hmax (hinc l hl e he))
    exact hvan l hl e he
  filter_upwards [htop] with x hx
  rw [Finset.sum_eq_zero (fun d _ => hx d), zero_add, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single e₀]
    · simp only [hone, one_mul]
    · exact fun e _ he => (he (hsing e)).elim
    · simp
  · exact fun l _ hl => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun r _ => by
      rw [hoff l hl e r, mul_zero]
  · simp

/-- The two finite reductions, without any comparison of the `m` coefficients. -/
theorem germCancellation : GermCancellationStatement.{u,v,w,z} :=
  ⟨ordinaryGermCancellation, stableGermCancellation⟩

end Langlands.Stabilization.Ordinary.Local
