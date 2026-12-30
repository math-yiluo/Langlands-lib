import Langlands.Stabilization.Geometric.HyperspecialIndependence

/-!
# Independence of ordinary residual blocks under hyperspecial transport

The local part transports the sum (8.1) along the identification of classes. The global part
expands the residual block of each family in its basis, restricts the expansion to the stable
elements by Global Theorem 1′(b), and compares the two expansions term by term.
-/

noncomputable section

open Langlands.Global

universe u v w r u' v' w' x

namespace Langlands.Stabilization.Geometric

namespace HyperspecialIndependence

/-- A vector of a subspace of linear forms, as the finite sum of its coordinates in a basis. -/
theorem val_eq_finsum {H : Type*} [AddCommGroup H] [Module ℂ H]
    {U : Submodule ℂ (H →ₗ[ℂ] ℂ)} {ι : Type*} (B : Module.Basis ι ℂ U) (y : U) :
    y.val = ∑ᶠ i, B.repr y i • (B i).val := by
  classical
  conv_lhs => rw [← B.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
    finsum_eq_sum_of_support_subset (s := (B.repr y).support)]
  · rfl
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    exact hi (by rw [h0, zero_smul])

/-- Under Global Theorem 1′(b), the residual block on `p` is the sum over the stable elements of
the basis of the residual coordinates times the stable distributions. -/
theorem residual_val_eq {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T) (C : CoefficientFamilies.{u,v,w,r} D)
    (p : ζ.Part V)
    (hv : ∀ d : D.delta p, (⟨p, d⟩ : D.ΔE) ∉ D.Δ → C.residualCoordinates .orbital p d = 0) :
    ((C.invariantBlocks .orbital p) - (C.properSum .orbital p)).val =
      ∑ᶠ d : {d : D.delta p // (⟨p, d⟩ : D.ΔE) ∈ D.Δ},
        C.residualCoordinates .orbital p d.val • (D.B p d.val).val := by
  classical
  have hr : C.residualCoordinates .orbital p =
      (D.B p).repr ((C.invariantBlocks .orbital p) - (C.properSum .orbital p)) := rfl
  rw [val_eq_finsum (D.B p), finsum_subtype_eq_finsum_cond
    (f := fun d => C.residualCoordinates .orbital p d • (D.B p d).val)]
  refine finsum_congr fun d => ?_
  rw [finsum_eq_if, ← hr]
  split_ifs with h
  · rfl
  · rw [hv d h, zero_smul]

end HyperspecialIndependence

open HyperspecialIndependence

/-- The reindexing in Arthur's remark after (8.1) preserves `r^G_M(ℓ)` and hence `s^G_M`. -/
theorem unramifiedTransport : UnramifiedTransportStatement.{u,v,w} := by
  intro X t E E' τ hfac hwt
  have ht : t = X.transferred := by
    funext q l
    calc t q l = ∑ᶠ k, E'.factor q l k * E'.weighted q k := E'.transferred_eq q l
      _ = ∑ᶠ k, E.factor q l (τ q k) * E.weighted q (τ q k) :=
          finsum_congr fun k => by rw [hfac, hwt]
      _ = ∑ᶠ k, E.factor q l k * E.weighted q k :=
          finsum_comp_equiv (τ q) (f := fun k => E.factor q l k * E.weighted q k)
      _ = X.transferred q l := (E.transferred_eq q l).symm
  subst ht
  exact ⟨rfl, rfl⟩

/-- MW VI.5.2(1) for the ordinary coefficients, on a semisimple part. -/
theorem hyperspecialIndependence : HyperspecialIndependenceStatement.{u,v,w,r,u',v',w',x} := by
  intro F _ _ G Z ζ V T D₁ D₂ C₁ C₂ p e he X t E E' τ hfac hwt Λ levi weight pairOf cls bS
    h₁ h₂ hv₁ hv₂
  obtain ⟨-, hs⟩ := unramifiedTransport X t E E' τ hfac hwt
  have key : ∀ d, C₂.residualCoordinates .orbital p (e d).val =
      C₁.residualCoordinates .orbital p d.val := by
    intro d
    rw [h₁ d, h₂ d, hs]
  rw [residual_val_eq D₁ C₁ p hv₁, residual_val_eq D₂ C₂ p hv₂, ← finsum_comp_equiv e]
  refine finsum_congr fun d => ?_
  rw [key d, he d]

/-- MW VI.5.2(1) for the ordinary coefficients, with Arthur's remark after (8.1). -/
theorem hyperspecialChoice : HyperspecialChoiceStatement.{u,v,w,r,u',v',w',x} :=
  ⟨unramifiedTransport, hyperspecialIndependence⟩

end Langlands.Stabilization.Geometric
