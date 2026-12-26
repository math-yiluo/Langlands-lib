import Langlands.Stabilization.Geometric.AdmissiblePolynomialCut
import Langlands.Global.PrincipalAdelesDiscreteProof

/-! # Separation of the obstructions to admissibility at one finite place -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

namespace AdmissiblePolynomialCut

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}

private def small : (w : Place F) → Set (placeCompletion F w)
  | .inl w => (show Set w.Completion from Metric.ball (0 : w.Completion) 1)
  | .inr v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))

private theorem small_open (w : Place F) : IsOpen (small w) := by
  cases w with
  | inl w => exact (show IsOpen (Metric.ball (0 : w.Completion) 1) from Metric.isOpen_ball)
  | inr v => exact Valued.isOpen_valuationSubring (v.adicCompletion F)

private theorem small_zero (w : Place F) : (0 : placeCompletion F w) ∈ small w := by
  cases w with
  | inl w => exact (show (0 : w.Completion) ∈ Metric.ball 0 1 from Metric.mem_ball_self zero_lt_one)
  | inr v => exact (v.adicCompletionIntegers F).zero_mem

private abbrev Points (F : Type u) [Field F] [NumberField F] (S : Finset (Place F)) :=
  ∀ w : S, placeCompletion F w.val

private def diagonal (S : Finset (Place F)) (x : F) : Points F S :=
  fun w => algebraMap F (placeCompletion F w.val) x

private def integral (S : Finset (Place F)) (x : F) : Prop :=
  ∀ v : FinitePlace F, Sum.inr v ∉ S → (x : v.adicCompletion F) ∈ v.adicCompletionIntegers F

private theorem eq_of_small (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    {x y : F} (hx : integral S x) (hy : integral S y)
    (hs : ∀ w : S, (diagonal S x - diagonal S y) w ∈ small w.val) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_mem_adicCompletionIntegers_of_forall_lt_one F
  · intro v
    change algebraMap F (v.adicCompletion F) (x - y) ∈ v.adicCompletionIntegers F
    rw [map_sub]
    by_cases hv : Sum.inr v ∈ S
    · exact hs ⟨Sum.inr v, hv⟩
    · exact (v.adicCompletionIntegers F).sub_mem (hx v hv) (hy v hv)
  · intro w
    have h := hs ⟨Sum.inl w, harch w⟩
    change algebraMap F w.Completion x - algebraMap F w.Completion y ∈ Metric.ball 0 1 at h
    rw [Metric.mem_ball, dist_zero_right, ← map_sub] at h
    change ‖((x - y : F) : w.Completion)‖ < 1 at h
    have hlt (z : F) (hz : ‖(z : w.Completion)‖ < 1) : w.1 z < 1 := by
      simpa [WithAbs.norm_toAbs_eq] using hz
    exact hlt (x - y) h

private theorem finite_integers (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    {K : Set (Points F S)} (hK : IsCompact K) :
    {x : F | diagonal S x ∈ K ∧ integral S x}.Finite := by
  let U : Set (Points F S) := Set.pi Set.univ fun w => small w.val
  have hu : IsOpen U := isOpen_set_pi Set.finite_univ fun w _ => small_open w.val
  have h0 : (0 : Points F S) ∈ U := fun w _ => small_zero w.val
  have ho : IsOpen {p : Points F S × Points F S | p.1 - p.2 ∈ U} :=
    hu.preimage (continuous_fst.sub continuous_snd)
  have h (x : Points F S) : ∃ W : Set (Points F S), IsOpen W ∧ x ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, a - b ∈ U := by
    obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := isOpen_prod_iff.mp ho x x
      (show x - x ∈ U by rw [sub_self]; exact h0)
    exact ⟨u ∩ v, hu.inter hv, ⟨hxu, hxv⟩, fun a ha b hb => huv (show (a, b) ∈ u ×ˢ v from ⟨ha.1, hb.2⟩)⟩
  choose W hW hx hd using h
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hW fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩
  have hf (i : Points F S) : {x : F | diagonal S x ∈ W i ∧ integral S x}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact eq_of_small harch hx.2 hy.2 (fun w => hd i _ hx.1 _ hy.1 w trivial)
  refine (s.finite_toSet.biUnion (fun i _ => hf i)).subset ?_
  rintro x ⟨hx, hi⟩
  obtain ⟨i, his, hw⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Set.mem_iUnion₂.mpr ⟨i, his, hw, hi⟩

theorem finite_polynomials (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S) {C : Set (PolynomialTuple F S)}
    (hb : CompactCoefficientBounds F S C) (d : ℕ)
    (hd : ∀ x ∈ C, (x ⟨Sum.inr v, hv⟩).natDegree ≤ d) :
    {p : Polynomial F | localizePolynomial F S p ∈ C ∧ IntegralOutside F S p}.Finite := by
  choose K hK hk using hb
  let seq (p : Polynomial F) (i : Fin (d+1)) := p.coeff i.val
  let P := {p : Polynomial F | localizePolynomial F S p ∈ C ∧ IntegralOutside F S p}
  have deg {p : Polynomial F} (hp : p ∈ P) : p.natDegree ≤ d := by
    have h := hd _ hp.1
    change (p.map (algebraMap F (v.adicCompletion F))).natDegree ≤ d at h
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F (v.adicCompletion F)).injective] at h
    exact h
  have inj : Set.InjOn seq P := by
    intro p hp q hq he
    apply Polynomial.ext
    intro i
    by_cases h : i < d + 1
    · exact congrFun he ⟨i, h⟩
    · have hi : d < i := Nat.lt_of_not_ge (fun hi => h (Nat.lt_succ_of_le hi))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg hp) hi),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg hq) hi)]
  apply Set.Finite.of_finite_image _ inj
  apply (Set.Finite.pi (t := fun i : Fin (d+1) =>
    {x : F | diagonal S x ∈ K i.val ∧ integral S x})
      (fun i => finite_integers harch (hK i.val))).subset
  rintro _ ⟨p, hp, rfl⟩ i _
  constructor
  · have h := hk i.val _ hp.1
    simp only [localizePolynomial, Polynomial.coeff_map] at h
    exact h
  · intro t ht
    have h := (diagonalPolynomial_integral_iff F p t i.val).mpr (hp.2 t ht i.val)
    rw [diagonalPolynomial, Polynomial.coeff_map] at h
    exact h

private theorem separate (v : FinitePlace F) {x y : ℕ → v.adicCompletion F} (h : x ≠ y) :
    ∃ U : Set (ℕ → v.adicCompletion F), IsClopen U ∧ x ∈ U ∧ y ∉ U := by
  obtain ⟨n, hn⟩ := Function.ne_iff.mp h
  let r := Valued.v.restrict (y n - x n)
  let f (z : ℕ → v.adicCompletion F) := z n - x n
  refine ⟨f ⁻¹' {t | Valued.v.restrict t < r},
    (Valued.isClopen_ball _ r).preimage ((continuous_apply n).sub continuous_const), ?_, ?_⟩
  · change Valued.v.restrict (x n - x n) < r
    rw [sub_self, map_zero]
    exact (Valuation.pos_iff Valued.v.restrict).mpr (sub_ne_zero.mpr (Ne.symm hn))
  · exact lt_irrefl r

private theorem cut (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (A B : Set (Polynomial F)) (ha : A.Finite) (hb : B.Finite) (hd : Disjoint A B) :
    let w : S := ⟨Sum.inr v, hv⟩
    ∃ U : Set (ℕ → placeCompletion F w.val), IsClopen U ∧
      (∀ p ∈ A, (fun n => (localizePolynomial F S p w).coeff n) ∈ U) ∧
      ∀ p ∈ B, (fun n => (localizePolynomial F S p w).coeff n) ∉ U := by
  let _ := ha.to_subtype
  let _ := hb.to_subtype
  let seq (p : Polynomial F) (n : ℕ) := (p.map (algebraMap F (v.adicCompletion F))).coeff n
  have h (p : A) (q : B) : seq p.val ≠ seq q.val := by
    intro he
    have hpq : p.val = q.val :=
      Polynomial.map_injective _ (algebraMap F (v.adicCompletion F)).injective
        (Polynomial.ext (congrFun he))
    exact Set.disjoint_left.mp hd (hpq ▸ p.property) q.property
  choose W hW hp hq using fun p q => separate v (h p q)
  refine ⟨⋃ p : A, ⋂ q : B, W p q, ?_, ?_, ?_⟩
  · exact isClopen_iUnion_of_finite fun p => isClopen_iInter_of_finite (hW p)
  · exact fun p ha => Set.mem_iUnion.mpr ⟨⟨p, ha⟩, Set.mem_iInter.mpr (hp ⟨p, ha⟩)⟩
  · intro q hb hq'
    obtain ⟨p, h⟩ := Set.mem_iUnion.mp hq'
    exact hq p ⟨q, hb⟩ (Set.mem_iInter.mp h ⟨q, hb⟩)

end AdmissiblePolynomialCut

open AdmissiblePolynomialCut in
/-- A clopen cutoff retaining any prescribed finite admissible family. -/
theorem admissiblePolynomialCut : AdmissiblePolynomialCutStatement.{u} := by
  intro F _ _ S harch v hv C w hc hd
  obtain ⟨d, hd⟩ := hd
  have hf := finite_polynomials harch v hv hc d hd
  refine ⟨hf, ?_⟩
  intro A ha hadm
  let B : Set (Polynomial F) := insert 0 {p | (localizePolynomial F S p ∈ C ∧
    IntegralOutside F S p) ∧ ¬ UnitOutside F S p.trailingCoeff}
  have hb : B.Finite := (hf.sep _).insert 0
  have hzero : localizePolynomial F S 0 = 0 := by
    funext i
    exact Polynomial.map_zero (algebraMap F (placeCompletion F i.val))
  have hab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro p hp (h | ⟨⟨_, hi⟩, hu⟩)
    · subst p
      exact hadm.2.1 ⟨0, hp, hzero⟩
    · exact hu (hadm.2.2 p ⟨p, hp, rfl⟩ hi)
  obtain ⟨U, hu, hgood, hbad⟩ := cut v hv A B ha hb hab
  refine ⟨U, hu, hgood, harch, ?_, ?_⟩
  · intro h
    have he := hbad 0 (Set.mem_insert _ _)
    rw [hzero] at he
    exact he h.2
  · intro p hp hi
    by_contra hn
    exact hbad p (Or.inr ⟨⟨hp.1, hi⟩, hn⟩) hp.2

end Langlands.Stabilization.Geometric
