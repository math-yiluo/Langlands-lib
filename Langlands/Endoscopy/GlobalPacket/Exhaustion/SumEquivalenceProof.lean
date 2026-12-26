import Langlands.Endoscopy.GlobalPacket.Exhaustion.SumEquivalence
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof

/-! # From a sum of individual trace characters to a unitary intertwiner -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w

namespace SumComparison

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : Type v} {K : I → Type w} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]

private def Diag (a : ∀ i, K i →L[ℂ] K i) (T : lp K 2 →L[ℂ] lp K 2) : Prop :=
  ∀ x i, T x i = a i (x i)

variable {a b : ∀ i, K i →L[ℂ] K i} {T U : lp K 2 →L[ℂ] lp K 2}

omit [∀ i, CompleteSpace (K i)] in
private theorem exists_diag (h : ∃ C : ℝ, ∀ i x, ‖a i x‖ ≤ C * ‖x‖) :
    ∃ T, Diag a T := by
  obtain ⟨C, h⟩ := h
  have le (x : lp K 2) (i : I) : ‖a i (x i)‖ ≤ ‖((C : ℂ) • x : lp K 2) i‖ := by
    change _ ≤ ‖(C : ℂ) • x i‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (h _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  let L : lp K 2 →ₗ[ℂ] lp K 2 :=
    { toFun := fun x => ⟨fun i => a i (x i), (lp.memℓp ((C : ℂ) • x)).mono' (le x)⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (a i) (x i) (y i))
      map_smul' := fun z x => lp.ext (funext fun i => map_smul (a i) z (x i)) }
  have bound (x : lp K 2) : ‖L x‖ ≤ ‖(C : ℂ)‖ * ‖x‖ := by
    rw [← norm_smul]
    exact lp.norm_mono (by norm_num) (le x)
  exact ⟨L.mkContinuous _ bound, fun _ _ => rfl⟩

omit [∀ i, CompleteSpace (K i)] in
private theorem Diag.single [DecidableEq I] (h : Diag a T) (i : I) (x : K i) :
    T (lp.single 2 i x) = lp.single 2 i (a i x) := by
  refine lp.ext (funext fun j => ?_)
  rw [h]
  by_cases hj : j = i
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]

private theorem Diag.adj (h : Diag a T) : Diag (star a) (star T) := by
  classical
  intro x i
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y (T.adjoint x i) = inner ℂ y ((a i).adjoint (x i))
  rw [← lp.inner_single_left, ContinuousLinearMap.adjoint_inner_right, h.single,
    lp.inner_single_left, ContinuousLinearMap.adjoint_inner_right]

omit [∀ i, CompleteSpace (K i)] in
private theorem Diag.mul (h : Diag a T) (k : Diag b U) : Diag (a * b) (T * U) := by
  intro x i
  change T (U x) i = a i (b i (x i))
  rw [h, k]

private theorem combined_basis [DecidableEq I] {s : I → Type w}
    (B : ∀ i, HilbertBasis (s i) ℂ (K i)) :
    ∃ E : HilbertBasis (Σ i, s i) ℂ (lp K 2),
      ∀ i j, E ⟨i,j⟩ = lp.single 2 i (B i j) := by
  classical
  let e : (Σ i, s i) → lp K 2 := fun p => lp.single 2 p.1 (B p.1 p.2)
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨k, l⟩
    simp only [e, lp.inner_single_left]
    by_cases h : i = k
    · subst k
      rw [lp.single_apply_self, orthonormal_iff_ite.mp (B i).orthonormal]
      simp
    · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, ite_eq_right (fun eq => h (congrArg Sigma.fst eq))]
  have hd : (Submodule.span ℂ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    refine lp.ext (funext fun i => ?_)
    change x i = 0
    apply (B i).repr.injective
    rw [map_zero]
    refine lp.ext (funext fun j => ?_)
    rw [HilbertBasis.repr_apply_apply, ← lp.inner_single_left]
    exact hx _ (Submodule.subset_span ⟨⟨i,j⟩, rfl⟩)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot he hd, fun i j => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private theorem has_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {κ : Type*} (B : HilbertBasis κ ℂ E) (R : E →L[ℂ] E) (hR : IsTraceClass R) :
    HasSum (fun j => inner ℂ (B j) (R (B j))) (operatorTrace R) := by
  obtain ⟨hs, ht⟩ := operatorTraceBasis E R κ B hR
  rw [ht]
  exact (Summable.of_norm hs).hasSum

private theorem Diag.trace (h : Diag a T) (ht : IsTraceClass T) (ha : ∀ i, IsTraceClass (a i)) :
    HasSum (fun i => operatorTrace (a i)) (operatorTrace T) := by
  classical
  choose s B _ using fun i => exists_hilbertBasis ℂ (K i)
  obtain ⟨E, hE⟩ := combined_basis (s := fun i => ↥(s i)) B
  apply (has_trace E T ht).sigma
  intro i
  simp only [hE, lp.inner_single_left, h.single, lp.single_apply_self]
  exact has_trace (B i) _ (ha i)

private theorem Diag.hs (h : Diag a T) (ha : ∀ i, IsTraceClass (star (a i) * a i))
    (hs : Summable (fun i => operatorTrace (star (a i) * a i))) : IsHilbertSchmidt T := by
  classical
  choose s B _ using fun i => exists_hilbertBasis ℂ (K i)
  obtain ⟨E, hE⟩ := combined_basis (s := fun i => ↥(s i)) B
  have part (i : I) : HasSum (fun j => ‖T (E ⟨i,j⟩)‖ ^ 2)
      (operatorTrace (star (a i) * a i)).re := by
    have hsum := Complex.reCLM.hasSum (has_trace (B i) _ (ha i))
    refine hsum.congr_fun ?_
    intro j
    symm
    change (inner ℂ (B i j) ((a i).adjoint (a i (B i j)))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, hE, h.single, lp.norm_single (by norm_num),
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  obtain ⟨s', B', _⟩ := exists_hilbertBasis ℂ (lp K 2)
  refine ⟨s', B', (hilbertSchmidtBasisIndependence _ _ _ _ T E B').1.mp ?_⟩
  rw [summable_sigma_of_nonneg fun _ => sq_nonneg _]
  refine ⟨fun i => (part i).summable, ?_⟩
  simp_rw [fun i => (part i).tsum_eq]
  exact (Complex.reCLM.hasSum hs.hasSum).summable

private abbrev Family (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : I → Type w) [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] :=
  (H →L[ℂ] H) × (∀ i, K i →L[ℂ] K i)

private def pairs (A : NonUnitalStarSubalgebra ℂ (Family H K)) :
    NonUnitalStarSubalgebra ℂ ((H →L[ℂ] H) × (lp K 2 →L[ℂ] lp K 2)) where
  carrier := {p | IsTraceClass p.2 ∧ ∃ a ∈ A, p.1 = a.1 ∧ Diag a.2 p.2}
  zero_mem' := ⟨isTraceClass_zero, 0, A.zero_mem, rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨hp, a, ha, hpa, h⟩ ⟨hq, b, hb, hqb, k⟩
    exact ⟨isTraceClass_add _ _ hp hq, a + b, A.add_mem ha hb, congrArg₂ (· + ·) hpa hqb,
      fun x i => congrArg₂ (· + ·) (h x i) (k x i)⟩
  smul_mem' := by
    rintro z p ⟨hp, a, ha, hpa, h⟩
    exact ⟨isTraceClass_smul _ _ hp, z • a, A.toSubmodule.smul_mem z ha, congrArg (z • ·) hpa,
      fun x i => congrArg (z • ·) (h x i)⟩
  mul_mem' := by
    rintro p q ⟨hp, a, ha, hpa, h⟩ ⟨_, b, hb, hqb, k⟩
    exact ⟨isTraceClass_precomp _ _ hp, a * b, A.mul_mem ha hb, congrArg₂ (· * ·) hpa hqb, h.mul k⟩
  star_mem' := by
    rintro p ⟨hp, a, ha, hpa, h⟩
    exact ⟨isTraceClass_adjoint _ hp, star a, A.star_mem' ha, congrArg star hpa, h.adj⟩

private theorem compare (hm : TraceMatchStatement.{u,max v w})
    (he : TraceEquivalenceStatement.{u,max v w})
    (A : NonUnitalStarSubalgebra ℂ (Family H K))
    (hb : ∀ a ∈ A, ∃ C : ℝ, ∀ i x, ‖a.2 i x‖ ≤ C * ‖x‖)
    (ht : ∀ a ∈ A, IsTraceClass a.1 ∧ (∀ i, IsTraceClass (a.2 i)) ∧
      HasSum (fun i => operatorTrace (a.2 i)) (operatorTrace a.1))
    (hl : ∀ x : H, (∀ a ∈ A, a.1 x = 0) → x = 0)
    (hr : ∀ i (y : K i), (∀ a ∈ A, a.2 i y = 0) → y = 0) :
    ∃ e : H ≃ₗᵢ[ℂ] lp K 2, ∀ a ∈ A, ∀ x i, e (a.1 x) i = a.2 i (e x i) := by
  have diag (a) (ha : a ∈ A) : ∃ T, Diag a.2 T ∧ IsHilbertSchmidt T := by
    obtain ⟨T, h⟩ := exists_diag (hb a ha)
    obtain ⟨-, htr, hsum⟩ := ht _ (A.mul_mem (A.star_mem' ha) ha)
    exact ⟨T, h, h.hs htr hsum.summable⟩
  have prod (a) (ha : a ∈ A) (b) (hb : b ∈ A) :
      ∃ T, (a.1 * b.1, T) ∈ pairs A ∧ Diag (a.2 * b.2) T := by
    obtain ⟨T, h, hT⟩ := diag a ha
    obtain ⟨U, k, hU⟩ := diag b hb
    exact ⟨T * U, ⟨hilbertSchmidtProductTraceClass _ _ U T hU hT,
      a * b, A.mul_mem ha hb, rfl, h.mul k⟩, h.mul k⟩
  have traces : ∀ p ∈ pairs A, IsTraceClass p.1 ∧ IsTraceClass p.2 ∧
      operatorTrace p.1 = operatorTrace p.2 := by
    rintro p ⟨hT, a, ha, hp, h⟩
    obtain ⟨h₁, h₂, hs⟩ := ht _ ha
    rw [hp]
    exact ⟨h₁, hT, hs.unique (h.trace hT h₂)⟩
  have left (x : H) (hx : ∀ p ∈ pairs A, p.1 x = 0) : x = 0 := by
    apply hl
    intro b hb
    apply hl
    intro a ha
    obtain ⟨T, hp, -⟩ := prod a ha b hb
    exact hx _ hp
  have right (x : lp K 2) (hx : ∀ p ∈ pairs A, p.2 x = 0) : x = 0 := by
    refine lp.ext (funext fun i => hr i (x i) ?_)
    intro b hb
    apply hr
    intro a ha
    obtain ⟨T, hp, h⟩ := prod a ha b hb
    change (a.2 * b.2) i (x i) = 0
    rw [← h, show T x = 0 from hx _ hp]
    rfl
  obtain ⟨e, h⟩ := he hm H (lp K 2) (pairs A) traces left right
  refine ⟨e, fun b hb x i => ?_⟩
  obtain ⟨U, hU, -⟩ := diag b hb
  have equal := right (e (b.1 x) - U (e x)) fun p hp => by
    rw [map_sub, sub_eq_zero]
    obtain ⟨hpT, a, ha, hp', hpa⟩ := hp
    have hp2 : (p.1 * b.1, p.2 * U) ∈ pairs A :=
      ⟨isTraceClass_precomp _ _ hpT, a * b, A.mul_mem ha hb,
        congrArg (· * b.1) hp', hpa.mul hU⟩
    rw [← h p ⟨hpT, a, ha, hp', hpa⟩]
    exact h _ hp2 x
  rw [sub_eq_zero.mp equal]
  exact hU _ i

end SumComparison

theorem sumEquivalence : SumEquivalenceStatement.{u,v,w} := by
  intro hm he H I K _ _ _ _ _ _ A
  exact SumComparison.compare hm he A

end Langlands.Endoscopy.GlobalPacket.Exhaustion
