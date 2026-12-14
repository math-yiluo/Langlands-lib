import Langlands.Covering.KazhdanPatterson.KPDiscreteFixedSpaceOccurrenceStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Langlands.Analysis Langlands.OperatorAlgebra Langlands.Algebra
open scoped InnerProductSpace

private theorem exists_scalar_projection {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [Nontrivial V] (A : StarSubalgebra ℂ (V →L[ℂ] V)) [FiniteDimensional ℂ A]
    (S : Set (V →L[ℂ] V)) (hc : ∀ s ∈ S, ∀ b ∈ A, s * b = b * s)
    (hi : ∀ Q : Submodule ℂ V, IsClosed (Q : Set V) → (∀ b ∈ A, ∀ x ∈ Q, b x ∈ Q) →
      (∀ s ∈ S, ∀ x ∈ Q, s x ∈ Q) → Q = ⊥ ∨ Q = ⊤) :
    ∃ p ∈ A, IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧ ∀ b ∈ A, ∃ c : ℂ, p * b * p = c • p := by
  have hclosed : IsClosed (A : Set (V →L[ℂ] V)) := A.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have heq : A.topologicalClosure = A := by
    apply SetLike.coe_injective
    rw [StarSubalgebra.topologicalClosure_coe, hclosed.closure_eq]
  have hprime := closure_prime A S hc hi
  rw [heq] at hprime
  let n := Module.finrank ℂ A
  have hpi (x : Fin (2 * n + 1) → V →L[ℂ] V) (hx : ∀ i, x i ∈ A) : standardPolynomial x = 0 := by
    let y : Fin (2 * n + 1) → A := fun i => ⟨x i, hx i⟩
    have hy := standardPolynomial_eq_zero_of_finrank_lt (k := ℂ) (B := A)
      (show n < 2 * n + 1 by omega) y
    have h := map_standardPolynomial (SubringClass.subtype A) y
    rw [hy, map_zero] at h
    exact h.symm
  obtain ⟨p, hpA, hp, hpp, hp0, hgood⟩ := exists_minimal_projection A hprime n hpi
  exact ⟨p, hpA, hp, hpp, hp0, fun _ => corner_eq_smul A hpA hp hpp hgood⟩

set_option maxHeartbeats 850000 in
/-- A minimal projection in the finite Hecke algebra selects an irreducible
subspace for the other action, with scalar compressed finite translations. -/
theorem kpDiscreteFixedSpaceOccurrence : KPDiscreteFixedSpaceOccurrenceStatement := by
  intro B H E _ _ _ _ _ π σ hσ hc hi K hne hfin
  let V := fixedSpace π K
  let A := heckeAlgebra π K
  let C := Set.range σ
  let S := cornerOp π K '' C
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hC : ∀ c ∈ C, ∀ b, c * π b = π b * c := by
    rintro _ ⟨h, rfl⟩ b
    exact hc h b
  have hstar : ∀ c ∈ C, star c ∈ C := by
    rintro _ ⟨h, rfl⟩
    refine ⟨h⁻¹, ?_⟩
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, inner_map_left hσ]
  have hcomm : ∀ s ∈ S, ∀ b ∈ A, s * b = b * s := cornerOp_mul_comm C hC hstar
  have hirr : ∀ Q : Submodule ℂ V, IsClosed (Q : Set V) → (∀ b ∈ A, ∀ x ∈ Q, b x ∈ Q) →
      (∀ s ∈ S, ∀ x ∈ Q, s x ∈ Q) → Q = ⊥ ∨ Q = ⊤ :=
    eq_bot_or_eq_top_of_invariant C hC fun Q hQ hb hs => hi Q hQ hb fun h => hs _ ⟨h, rfl⟩
  obtain ⟨p, hpA, hp, hpp, hp0, hsc⟩ := exists_scalar_projection A S hcomm hirr
  have hpp' (x : V) : p (p x) = p x := DFunLike.congr_fun hpp x
  have hsV (h : H) (x : V) : (cornerOp π K (σ h) x : E) = σ h x :=
    coe_proj_of_mem (mem_fixedSpace_of_commute (hC _ ⟨h, rfl⟩) x.property)
  have hsS (h : H) : cornerOp π K (σ h) ∈ S := ⟨σ h, ⟨h, rfl⟩, rfl⟩
  let P := V.subtypeL.comp (p.comp (proj π K))
  let W := (P - ContinuousLinearMap.id ℂ E).ker
  have hw (x : E) : x ∈ W ↔ P x = x := by
    change P x - x = 0 ↔ P x = x
    exact sub_eq_zero
  have hWV : W ≤ V := fun x hx => (hw x).mp hx ▸ (p (proj π K x)).property
  have hfix (x : V) : (x : E) ∈ W ↔ p x = x := by
    rw [hw]
    change (p (proj π K x) : E) = x.val ↔ _
    rw [proj_coe, Subtype.ext_iff]
  have hscalar (b) (hb : b ∈ A) : ∃ c : ℂ, ∀ x : V, p x = x → p (b x) = c • x := by
    obtain ⟨c, he⟩ := hsc b hb
    refine ⟨c, fun x hx => ?_⟩
    have h : p (b (p x)) = c • p x := DFunLike.congr_fun he x
    rwa [hx] at h
  refine ⟨W, hWV, ⟨?_, ContinuousLinearMap.isClosed_ker _, ?_, ?_⟩, ?_⟩
  · intro hbot
    apply hp0
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (show (p x : E) ∈ (⊥ : Submodule ℂ E) from hbot.le ((hfix _).mpr (hpp' x)))
  · intro h x hx
    let y : V := ⟨x, hWV hx⟩
    change σ h y.val ∈ W
    rw [← hsV, hfix]
    have he := DFunLike.congr_fun (hcomm _ (hsS h) p hpA) y
    change cornerOp π K (σ h) (p y) = p (cornerOp π K (σ h) y) at he
    rw [(hfix y).mp hx] at he
    exact he.symm
  · intro Q hQ hQc hQi
    let R : Submodule ℂ V := ⨅ b : A, Q.comap (V.subtypeL.comp (p.comp b.val)).toLinearMap
    have hr (x : V) : x ∈ R ↔ ∀ b ∈ A, (p (b x) : E) ∈ Q := by
      unfold R
      rw [Submodule.mem_iInf]
      exact ⟨fun h b hb => h ⟨b, hb⟩, fun h b => h b.val b.property⟩
    have hRc : IsClosed (R : Set V) := by
      simp only [R, Submodule.coe_iInf]
      exact isClosed_iInter fun b => hQc.preimage (V.subtypeL.comp (p.comp b.val)).continuous
    have hRb : ∀ a ∈ A, ∀ x ∈ R, a x ∈ R := by
      intro a ha x hx
      exact (hr _).mpr fun b hb => (hr x).mp hx (b * a) (A.mul_mem hb ha)
    have hRs : ∀ s ∈ S, ∀ x ∈ R, s x ∈ R := by
      rintro s ⟨_, ⟨h, rfl⟩, rfl⟩ x hx
      apply (hr _).mpr
      intro b hb
      have he : cornerOp π K (σ h) (p (b x)) = p (b (cornerOp π K (σ h) x)) :=
        DFunLike.congr_fun (hcomm _ (hsS h) (p * b) (A.mul_mem hpA hb)) x
      rw [← he, hsV]
      exact hQi h _ ((hr x).mp hx b hb)
    rcases hirr R hRc hRb hRs with h | h
    · left
      apply eq_bot_iff.mpr
      intro x hx
      let y : V := ⟨x, hWV (hQ hx)⟩
      have hy : y ∈ R := by
        apply (hr y).mpr
        intro b hb
        obtain ⟨c, hc'⟩ := hscalar b hb
        rw [hc' y ((hfix y).mp (hQ hx))]
        exact Q.smul_mem c hx
      exact congrArg Subtype.val (show y = 0 from h.le hy)
    · right
      apply le_antisymm hQ
      intro x hx
      let y : V := ⟨x, hWV hx⟩
      have hy : y ∈ R := h.ge Submodule.mem_top
      have hpy : (p y : E) ∈ Q := (hr y).mp hy 1 A.one_mem
      rwa [(hfix y).mp hx] at hpy
  · intro b
    obtain ⟨c, h⟩ := hscalar (heckeOp π K b) (heckeOp_mem b)
    refine ⟨c, ?_⟩
    intro x hx y hy
    let u : V := ⟨x, hWV hx⟩
    let v : V := ⟨y, hWV hy⟩
    calc
      ⟪y, π b x⟫_ℂ = ⟪v, heckeOp π K b u⟫_ℂ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v (π b x)).symm
      _ = ⟪v, p (heckeOp π K b u)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left p, ← ContinuousLinearMap.star_eq_adjoint,
          hp.star_eq, (hfix v).mp hy]
      _ = c * ⟪y, x⟫_ℂ := by rw [h u ((hfix u).mp hx), inner_smul_right]; rfl

end Langlands.KazhdanPatterson
