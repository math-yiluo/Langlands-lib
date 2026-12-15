import Langlands.Shimura.Unitary.HarrisClozelMultiplicityAction
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Nonvanishing twisted trace for a finite family of commuting actions -/

noncomputable section

open Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Shimura.HarrisClozel

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- There is no nonzero proper closed subspace invariant under every action. -/
def JointlyIrreducible {n : ℕ} (π : Fin n → G →* (E →L[ℂ] E)) : Prop :=
  ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
    (∀ i g, ∀ x ∈ Q, π i g x ∈ Q) → Q = ⊥ ∨ Q = ⊤

namespace JointlyIrreducible

variable {n : ℕ} {π : Fin (n + 1) → G →* (E →L[ℂ] E)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : G →* (H →L[ℂ] H)}

theorem total (h : JointlyIrreducible π)
    (hc : ∀ (i : Fin n) g a, Commute (π i.succ g) (π 0 a))
    (ho : ∃ T : boundedIntertwiners σ (π 0), T.val ≠ 0) :
    (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ (π 0)) (x : H),
      z = T.val x}).topologicalClosure = ⊤ := by
  let L := Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ (π 0)) (x : H), z = T.val x}
  apply (h L.topologicalClosure L.isClosed_topologicalClosure ?_).resolve_left
  · intro hz
    obtain ⟨T, ht⟩ := ho
    apply ht
    ext1 x
    have hx : T.val x ∈ L.topologicalClosure := L.le_topologicalClosure
      (Submodule.subset_span ⟨T, x, rfl⟩)
    rw [hz] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  · intro i g
    change L.topologicalClosure ≤ L.topologicalClosure.comap (π i g).toLinearMap
    apply Submodule.topologicalClosure_minimal _ _ (L.isClosed_topologicalClosure.preimage (π i g).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨T, x, rfl⟩
    change π i g (T.val x) ∈ L.topologicalClosure
    apply L.le_topologicalClosure
    apply Submodule.subset_span
    cases i using Fin.cases with
    | zero => exact ⟨T, σ g x, (T.property g x).symm⟩
    | succ j =>
      refine ⟨⟨(π j.succ g).comp T.val, ?_⟩, x, rfl⟩
      intro a y
      simp only [ContinuousLinearMap.comp_apply]
      rw [T.property a y]
      exact DFunLike.congr_fun (hc j g a).eq _

variable [CompleteSpace E]

theorem tail {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (h : JointlyIrreducible π) (hc : ∀ (i : Fin n) g a, Commute (π i.succ g) (π 0 a))
    (P : IsotypicProduct σ (π 0) M) :
    JointlyIrreducible (fun i : Fin n => P.action (π i.succ) (hc i)) := by
  intro Q hq hi
  let L := Submodule.span ℂ {z : E | ∃ x r, r ∈ Q ∧ z = P.J x r}
  have he (r : M) : P.J P.v r ∈ L.topologicalClosure ↔ r ∈ Q := by
    refine ⟨fun hr => ?_, fun hr => L.le_topologicalClosure (Submodule.subset_span
      ⟨P.v, r, hr, rfl⟩)⟩
    have hk : L.topologicalClosure ≤ Q.comap (P.J P.v).adjoint.toLinearMap := by
      apply Submodule.topologicalClosure_minimal _ _ (hq.preimage (P.J P.v).adjoint.continuous)
      apply Submodule.span_le.mpr
      rintro _ ⟨x, s, hs, rfl⟩
      change (P.J P.v).adjoint (P.J x s) ∈ Q
      rw [P.extract]
      exact Q.smul_mem _ hs
    have hv : (P.J P.v).adjoint (P.J P.v r) ∈ Q := hk hr
    rwa [P.retract] at hv
  have hinv (i : Fin (n + 1)) (g : G) : ∀ z ∈ L.topologicalClosure, π i g z ∈ L.topologicalClosure := by
    change L.topologicalClosure ≤ L.topologicalClosure.comap (π i g).toLinearMap
    apply Submodule.topologicalClosure_minimal _ _ (L.isClosed_topologicalClosure.preimage (π i g).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨x, r, hr, rfl⟩
    change π i g (P.J x r) ∈ L.topologicalClosure
    apply L.le_topologicalClosure
    apply Submodule.subset_span
    cases i using Fin.cases with
    | zero => exact ⟨σ g x, r, hr, P.act g x r⟩
    | succ j => exact ⟨x, _, hi j g r hr, P.action_apply _ (hc j) g x r⟩
  rcases h _ L.isClosed_topologicalClosure hinv with hb | ht
  · left
    rw [Submodule.eq_bot_iff]
    intro r hr
    have hz := (he r).mpr hr
    rw [hb, Submodule.mem_bot] at hz
    exact P.injective_v (hz.trans (map_zero _).symm)
  · right
    exact top_unique fun r _ => (he r).mp (ht.symm ▸ Submodule.mem_top)

private theorem empty {ρ : Fin 0 → G →* (E →L[ℂ] E)} (h : JointlyIrreducible ρ)
    (Y : E →L[ℂ] E) (hy : Y ≠ 0) : IsTraceClass Y ∧ operatorTrace Y ≠ 0 := by
  classical
  have : Nontrivial E := by
    by_contra! he
    exact hy (Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have ht : Submodule.span ℂ {v} = ⊤ := by
    apply (h _ (Submodule.span ℂ {v}).closed_of_finiteDimensional
      (fun i => Fin.elim0 i)).resolve_left
    intro hb
    have hz := Submodule.mem_span_singleton_self (R := ℂ) v
    rw [hb, Submodule.mem_bot] at hz
    simp [hz] at hv
  have hs (x : E) : ∃ c : ℂ, c • v = x := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℂ {v} by rw [ht]; trivial)
  let w := fun _ : Unit => v
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [w, hv]
  have hp : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by simp [w, Set.range_const, ht]
  let b := HilbertBasis.mkOfOrthogonalEqBot hw hp
  have hb : (b : Unit → E) = w := HilbertBasis.coe_mkOfOrthogonalEqBot hw hp
  let _ : FiniteDimensional ℂ E := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  have hc := isTraceClass_of_finiteDimensional Y
  refine ⟨hc, ?_⟩
  obtain ⟨a, ha⟩ := hs (Y v)
  have hn : a ≠ 0 := by
    intro hz
    apply hy
    ext1 x
    obtain ⟨c, rfl⟩ := hs x
    rw [map_smul, ← ha, hz, zero_smul, smul_zero]
    rfl
  rw [(operatorTraceBasis E Y _ b hc).2]
  simpa only [traceIn, hb, w, tsum_fintype, Fintype.sum_unique, ← ha, inner_smul_right,
    hvv, mul_one] using hn

private theorem list_action {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] {ρ : G →* (E →L[ℂ] E)} (P : IsotypicProduct σ ρ M)
    (X : Fin n → E →L[ℂ] E) (hx : ∀ i a, Commute (X i) (ρ a)) (l : List (Fin n))
    (x : H) (r : M) :
    (l.map X).prod (P.J x r) = P.J x ((l.map fun i => P.compress (X i)).prod r) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    change X i ((l.map X).prod (P.J x r)) = _
    rw [ih, P.compress_apply _ (hx i)]
    rfl

/-- Local nonzero traces force a trace-class twisted product with nonzero trace. -/
theorem trace_ne {k : ℕ} {ρ : Fin k → G →* (E →L[ℂ] E)} (h : JointlyIrreducible ρ)
    (hu : ∀ i g x y, inner ℂ (ρ i g x) (ρ i g y) = inner ℂ x y)
    (hc : ∀ i j, i ≠ j → ∀ g a, Commute (ρ i g) (ρ j a))
    (X : Fin k → E →L[ℂ] E) (hx : ∀ i j, i ≠ j → ∀ a, Commute (X i) (ρ j a))
    (Y : E →L[ℂ] E) (hy : Y ≠ 0) (hf : ∀ i, Nonempty (TwistedOccurrence (ρ i) (X i) Y)) :
    IsTraceClass (((List.finRange k).map X).prod * Y) ∧
      operatorTrace (((List.finRange k).map X).prod * Y) ≠ 0 := by
  induction k generalizing E with
  | zero => simpa using h.empty Y hy
  | succ k ih =>
    have hc0 (i : Fin k) := hc i.succ 0 (Fin.succ_ne_zero i)
    have hx0 (i : Fin k) := hx i.succ 0 (Fin.succ_ne_zero i)
    obtain ⟨F⟩ := hf 0
    obtain ⟨M, hm, ⟨P⟩⟩ := IsotypicProduct.exists_product F.σ (ρ 0) F.unitary (hu 0)
      F.irr (h.total hc0 F.occurs)
    let B := P.residual F.U Y
    have hb (x : F.V) (r : M) : Y (P.J x r) = P.J (F.U x) (B r) :=
      P.residual_apply F.U Y F.θ F.surj F.local_twist F.twist x r
    have hn : B ≠ 0 := by
      intro hz
      apply hy
      apply P.toHilbertProduct.ext
      intro x r
      rw [hb, hz]
      simp
    let Z := fun i : Fin k => P.compress (X i.succ)
    have ht := h.tail hc0 P
    obtain ⟨hT, htr⟩ := ih ht (fun i => P.action_inner _ (hc0 i) (hu i.succ))
      (fun i j hij g a => P.compress_commute (hc0 i g) (hc0 j a)
        (hc _ _ (Fin.succ_injective _ |>.ne hij) g a)) Z
      (fun i j hij a => P.compress_commute (hx0 i) (hc0 j a)
        (hx _ _ (Fin.succ_injective _ |>.ne hij) a)) B hn
      (fun i => P.occurrence _ (hc0 i) (hu i.succ) (hx0 i) (hf i.succ).some F.U B hb)
    let C := ((List.finRange (k + 1)).map X).prod * Y
    have he (x : F.V) (r : M) : C (P.J x r) =
        P.J (F.A x) ((((List.finRange k).map Z).prod * B) r) := by
      unfold C
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      change X 0 ((((List.finRange k).map (X ∘ Fin.succ)).prod) (Y (P.J x r))) = _
      rw [hb, list_action P (X ∘ Fin.succ) hx0]
      exact F.test ⟨P.J.flip ((((List.finRange k).map Z).prod * B) r),
        fun g z => (P.act g z _).symm⟩ x
    refine ⟨P.toHilbertProduct.traceClass F.nuclear hT he, ?_⟩
    change operatorTrace C ≠ 0
    rw [P.toHilbertProduct.trace F.nuclear hT he]
    exact mul_ne_zero F.trace_ne htr

end JointlyIrreducible
end Langlands.Shimura.HarrisClozel
