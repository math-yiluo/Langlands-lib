import Langlands.Stabilization.Local.Archimedean.DiscreteInduction

namespace Langlands.Stabilization.Local.Archimedean

/-- For a fixed elliptic inducing pair, the possible Levi indices and actions
bound the set of discrete triples (Mœglin–Waldspurger, IX.8.4 (2)). -/
theorem discreteInduction : DiscreteInductionStatement := by
  classical
  intro E _ _ P
  -- The shift determines the twist for each fixed action.
  have twist_unique (j : P.L) (r : P.W j) (ν μ : P.allowed j)
      (hν : ∀ x, P.lift j ν ((P.w j r).symm x) - P.lift j ν x = P.shift j r x)
      (hμ : ∀ x, P.lift j μ ((P.w j r).symm x) - P.lift j μ x = P.shift j r x) :
      ν = μ := by
    let T : P.A j →ₗ[ℝ] P.A j := (P.w j r).symm.toLinearMap - LinearMap.id
    have inj : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      change (P.w j r).symm x - x = 0 at hx
      apply P.fixed j r
      exact ((P.w j r).symm_apply_eq.mp (sub_eq_zero.mp hx)).symm
    apply P.inj j
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective inj y
    change P.lift j ν ((P.w j r).symm x - x) = P.lift j μ ((P.w j r).symm x - x)
    rw [map_sub, map_sub, hν, hμ]
  -- Choose one witnessing action per triple. Several actions may witness a single triple.
  let ν (q : P.triples) : P.allowed q.val.1.1 :=
    ⟨q.val.2, P.central _ _ _ q.property⟩
  have disc (q : P.triples) := P.discrete _ _ (ν q) q.property
  let code (q : P.triples) : Σ j, P.W j := ⟨q.val.1.1, (disc q).choose⟩
  have hinj : Function.Injective code := by
    rintro ⟨⟨⟨j, π⟩, x⟩, hx⟩ ⟨⟨⟨k, ρ⟩, y⟩, hy⟩ heq
    have h₁ := (disc ⟨⟨⟨j, π⟩, x⟩, hx⟩).choose_spec
    have h₂ := (disc ⟨⟨⟨k, ρ⟩, y⟩, hy⟩).choose_spec
    have hj : j = k := congrArg Sigma.fst heq
    subst k
    have hr := eq_of_heq (Sigma.mk.inj heq).2
    rw [hr] at h₁
    have hxy : x = y := congrArg Subtype.val (twist_unique j _ _ _ h₁ h₂)
    subst y
    have hp := P.unique j x π ρ hx hy
    subst ρ
    rfl
  have ht : P.triples.Finite := Set.finite_coe_iff.mp (Finite.of_injective code hinj)
  refine ⟨ht, (ht.image Prod.fst).subset ?_, ht.image _, ?_⟩
  · rintro q ⟨x, hx⟩
    exact ⟨(q, x), hx, rfl⟩
  · intro j π hπ hj
    refine ⟨(⟨j, π⟩, 0), hπ, ?_⟩
    change P.plane j 0 = Set.univ
    ext x
    simp [DiscreteInduction.plane, hj]

end Langlands.Stabilization.Local.Archimedean
