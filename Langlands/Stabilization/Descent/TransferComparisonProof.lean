import Langlands.Stabilization.Descent.TransferComparison

/-! # Comparing the adelic cocycles and multiplying the local limits -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Filter Topology

universe u v

private theorem project_pair {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {D E : CoeffComplex Γ} [Subsingleton D.C] [Subsingleton E.A]
    (q : D.Map E) (y : D.cycles) (x : E.cycles) (t : E.B)
    (hb : ∀ σ, x.val.2.1 σ = E.β σ t / t * q.b (y.val.2.1 σ))
    (hc : x.val.2.2 = E.g t) :
    E.classOf x = q.onH0 (D.classOf y) := by
  change (x : E.H0) = (q.cycles y : E.H0)
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ∃ z, E.boundary z = x.val / q.triples y.val
  refine ⟨(1, t), Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)⟩
  · funext σ
    change E.f 1 * E.β σ t / t = x.val.2.1 σ / q.b (y.val.2.1 σ)
    rw [map_one, one_mul, hb, mul_div_cancel_right]
  · change E.g t = x.val.2.2 / q.c y.val.2.2
    rw [hc, Subsingleton.elim y.val.2.2 1, map_one, div_one]

/-- The total boundary gives the pairing identity. The product formula
then cancels the remaining global contribution to the limit. -/
theorem transferComparison : TransferComparisonStatement.{u,v} := by
  intro Γ _ _ D E _ _ _ q y x t p s S R _ _ _ W _ below χ T _ ω X l _ II imp impBar
    norm ratio δ hb hc hdual hprod hII hi hiBar hn hr hδ
  have he := project_pair q y x t hb hc
  have hp : p (E.classOf x) = s (D.classOf y) := by
    rw [he, ← hdual]
    rfl
  have hlocal : Tendsto (fun z => ∏ v, II v z) l (𝓝 1) := by
    let a := fun v => ∏ r, ∏ w with below r w = v, χ r w
    have ha : ∏ v, a v = 1 := by
      unfold a
      rw [Finset.prod_comm]
      exact Finset.prod_eq_one fun r _ =>
        (Finset.prod_fiberwise Finset.univ (below r) (χ r)).trans (hprod r)
    have h := tendsto_finsetProd (f := II) (a := a) Finset.univ (fun v _ => hII v)
    rwa [ha] at h
  refine ⟨he, hp, hlocal, tendsto_nhds_unique hδ ?_⟩
  have hnorm := tendsto_finsetProd (f := norm) (a := ω) Finset.univ (fun v _ => hn v)
  have hlim := (hlocal.mul (hi.mul hiBar.inv)).mul hnorm
  rw [hp, mul_inv_cancel, one_mul, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [hr] with z hz using hz.symm

end Langlands.Stabilization.Descent
