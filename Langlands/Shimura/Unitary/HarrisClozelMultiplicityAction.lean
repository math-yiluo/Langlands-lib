import Langlands.Shimura.Unitary.HarrisClozelIsotypicProduct

/-! # Commuting actions and local traces on the multiplicity space -/

noncomputable section

open Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Shimura.HarrisClozel

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A single local occurrence with compatible twists and a trace-class local test.
The identity on intertwiners specifies the effect of the ambient test `X`. -/
structure TwistedOccurrence (π : G →* (E →L[ℂ] E)) (X Y : E →L[ℂ] E) where
  V : Type
  [normed : NormedAddCommGroup V]
  [space : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  σ : G →* (V →L[ℂ] V)
  unitary : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y
  irr : IsTopologicallyIrreducible σ
  occurs : ∃ T : boundedIntertwiners σ π, T.val ≠ 0
  θ : G → G
  surj : Function.Surjective θ
  U : V ≃ₗᵢ[ℂ] V
  local_twist : ∀ g x, U (σ g x) = σ (θ g) (U x)
  twist : ∀ g z, Y (π g z) = π (θ g) (Y z)
  A : V →L[ℂ] V
  nuclear : IsTraceClass A
  trace_ne : operatorTrace A ≠ 0
  test : ∀ (T : boundedIntertwiners σ π) x, X (T.val (U x)) = T.val (A x)

attribute [instance] TwistedOccurrence.normed TwistedOccurrence.space TwistedOccurrence.complete

namespace IsotypicProduct

variable {H M : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M] [CompleteSpace E]
  {σ : G →* (H →L[ℂ] H)} {π : G →* (E →L[ℂ] E)} (P : IsotypicProduct σ π M)

lemma injective_v : Function.Injective (P.J P.v) := Function.LeftInverse.injective P.retract

/-- A commuting action induces an action on the multiplicity space. -/
def action (ρ : G →* (E →L[ℂ] E)) (hc : ∀ g a, Commute (ρ g) (π a)) :
    G →* (M →L[ℂ] M) where
  toFun g := P.compress (ρ g)
  map_one' := by
    ext1 r
    apply P.injective_v
    rw [← P.compress_apply _ (hc 1), map_one]
    rfl
  map_mul' g a := by
    ext1 r
    apply P.injective_v
    change P.J P.v (P.compress (ρ (g * a)) r) = P.J P.v (P.compress (ρ g) (P.compress (ρ a) r))
    rw [← P.compress_apply _ (hc _), ← P.compress_apply _ (hc g), ← P.compress_apply _ (hc a),
      map_mul]
    rfl

theorem action_apply (ρ : G →* (E →L[ℂ] E)) (hc : ∀ g a, Commute (ρ g) (π a))
    (g : G) (x : H) (r : M) : ρ g (P.J x r) = P.J x (P.action ρ hc g r) :=
  P.compress_apply _ (hc g) x r

theorem action_inner (ρ : G →* (E →L[ℂ] E)) (hc : ∀ g a, Commute (ρ g) (π a))
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) (g : G) (r s : M) :
    inner ℂ (P.action ρ hc g r) (P.action ρ hc g s) = inner ℂ r s := by
  have h := hu g (P.J P.v r) (P.J P.v s)
  simpa only [P.action_apply ρ hc, P.pairing, P.unit, one_mul] using h

theorem compress_commute {X Y : E →L[ℂ] E} (hx : ∀ a, Commute X (π a))
    (hy : ∀ a, Commute Y (π a)) (h : Commute X Y) : Commute (P.compress X) (P.compress Y) := by
  show P.compress X * P.compress Y = P.compress Y * P.compress X
  ext1 r
  apply P.injective_v
  change P.J P.v (P.compress X (P.compress Y r)) = P.J P.v (P.compress Y (P.compress X r))
  simp only [← P.compress_apply X hx, ← P.compress_apply Y hy]
  exact DFunLike.congr_fun h.eq (P.J P.v r)

private theorem adjoint_action (ρ : G →* (E →L[ℂ] E)) (hc : ∀ g a, Commute (ρ g) (π a))
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) (x : H) (g : G) (z : E) :
    (P.J x).adjoint (ρ g z) = P.action ρ hc g ((P.J x).adjoint z) := by
  let D : boundedIntertwiners (P.action ρ hc) ρ := ⟨P.J x,
    fun a r => (P.action_apply ρ hc a x r).symm⟩
  exact adjoint_mem_boundedIntertwiners _ _ (P.action_inner ρ hc hu) hu D g z

/-- The other local occurrences survive splitting off the first irreducible factor. -/
theorem occurrence (ρ : G →* (E →L[ℂ] E)) (hc : ∀ g a, Commute (ρ g) (π a))
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    {X Y : E →L[ℂ] E} (hx : ∀ a, Commute X (π a)) (F : TwistedOccurrence ρ X Y)
    (U : H ≃ₗᵢ[ℂ] H) (B : M →L[ℂ] M) (hb : ∀ x r, Y (P.J x r) = P.J (U x) (B r)) :
    Nonempty (TwistedOccurrence (P.action ρ hc) (P.compress X) B) := by
  refine ⟨⟨F.V, F.σ, F.unitary, F.irr, ?_, F.θ, F.surj, F.U, F.local_twist, ?_,
    F.A, F.nuclear, F.trace_ne, ?_⟩⟩
  · obtain ⟨T, ht⟩ := F.occurs
    by_contra hn
    apply ht
    ext1 w
    let L := innerSL ℂ (T.val w)
    have hk : (⊤ : Submodule ℂ E) ≤ L.ker := by
      rw [← P.total]
      apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨x, r, rfl⟩
      let D : boundedIntertwiners F.σ (P.action ρ hc) := ⟨(P.J x).adjoint.comp T.val, by
        intro g u
        simp only [ContinuousLinearMap.comp_apply]
        rw [T.property g u, P.adjoint_action ρ hc hu]⟩
      have hd : D.val = 0 := Classical.byContradiction fun h => hn ⟨D, h⟩
      have hz : (P.J x).adjoint (T.val w) = 0 := DFunLike.congr_fun hd w
      change inner ℂ (T.val w) (P.J x r) = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_left]
    exact inner_self_eq_zero.mp (hk (Submodule.mem_top (x := T.val w)))
  · intro g r
    apply P.injective_v
    have h := F.twist g (P.J (U.symm P.v) r)
    simpa only [hb, P.action_apply ρ hc, U.apply_symm_apply] using h
  · intro T x
    let D : boundedIntertwiners F.σ ρ := ⟨(P.J P.v).comp T.val, by
      intro g z
      simp only [ContinuousLinearMap.comp_apply, P.action_apply ρ hc]
      rw [T.property g z]⟩
    apply P.injective_v
    rw [← P.compress_apply _ hx]
    exact F.test D x

end IsotypicProduct
end Langlands.Shimura.HarrisClozel
