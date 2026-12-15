import Langlands.Endoscopy.Parameter.AssociatedLStatement
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.FieldTheory.Separable

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Polynomial
universe u

/-- Along powers of a torus element, polynomial coordinates involve finitely many
geometric progressions. A polynomial vanishing on their ratios kills the sequence
when its coefficients are paired with the successive terms. -/
private lemma finite_ratios {ι : Type*} (x : ℕ → ι → ℂ)
    (hx : ∀ j, (∀ n, x n j = 0) ∨ ∃ a : ℂ, ∀ n, x n j = a ^ n)
    (p : MvPolynomial ι ℂ) (b : ℂ) :
    ∃ s : Finset ℂ, ∀ q : ℂ[X], (∀ a ∈ s, q.eval a = 0) →
      ∑ n ∈ Finset.range (q.natDegree + 1),
        q.coeff n * b ^ n * MvPolynomial.eval (x n) p = 0 := by
  classical
  induction p using MvPolynomial.induction_on generalizing b with
  | C c =>
    refine ⟨{b}, fun q hq => ?_⟩
    simp only [MvPolynomial.eval_C, ← Finset.sum_mul, ← eval_eq_sum_range, hq b (by simp),
      zero_mul]
  | add p r hp hr =>
    obtain ⟨s, hs⟩ := hp b
    obtain ⟨t, ht⟩ := hr b
    refine ⟨s ∪ t, fun q hq => ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hs q (fun a ha => hq a (Finset.mem_union_left _ ha)),
        ht q (fun a ha => hq a (Finset.mem_union_right _ ha)), add_zero]
  | mul_X p j hp =>
    rcases hx j with h | ⟨a, h⟩
    · exact ⟨∅, fun q _ => by simp [h]⟩
    obtain ⟨s, hs⟩ := hp (b * a)
    refine ⟨s, fun q hq => Eq.trans (Finset.sum_congr rfl ?_) (hs q hq)⟩
    intro n _
    rw [map_mul, MvPolynomial.eval_X, h, mul_pow]
    ac_rfl

variable {k : LocalKind} {W : Type u} [Group W] {N : ℕ}
    [TopologicalSpace W] [IsTopologicalGroup W]

private def torusHom (ν : WeilNorm W) (ψ : AHom k W N) : W →* ComplexGL N :=
  ψ.comp ((MonoidHom.inr (LSource k W) SL₂).comp ν.diagonal)

private lemma torus_entry (ν : WeilNorm W) {ψ : AHom k W N} (hψ : AlgebraicA ψ)
    (i j : Fin N) : ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ w,
    (torusHom ν ψ w).val i j = MvPolynomial.eval (jointEntries 1 (ν.diagonal w)) p := by
  obtain ⟨p, hp⟩ := hψ i j
  refine ⟨p, fun w => ?_⟩
  simpa only [map_one] using! hp 1 (ν.diagonal w)

private lemma diagonal_entries (ν : WeilNorm W) (w : W) :
    (ν.diagonal w).val = Matrix.diagonal fun i =>
      if i = 0 then (ν.half w : ℂ) else if i = 1 then (ν.half w : ℂ)⁻¹ else 1 :=
  Matrix.SpecialLinearGroup.diag2n_coe zero_ne_one _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')

private lemma torus_ratios (ν : WeilNorm W) (w : W) (j : Bool × Fin 2 × Fin 2) :
    (∀ n : ℕ, jointEntries 1 (ν.diagonal (w ^ n)) j = 0) ∨
    ∃ a : ℂ, ∀ n : ℕ, jointEntries 1 (ν.diagonal (w ^ n)) j = a ^ n := by
  rcases j with ⟨b, i, j⟩
  cases b
  · by_cases h : i = j
    · exact Or.inr ⟨1, fun n => by simp [jointEntries, entries, h]⟩
    · exact Or.inl fun n => by simp [jointEntries, entries, h]
  by_cases h : i = j
  · subst j
    refine Or.inr ⟨if i = 0 then (ν.half w : ℂ) else if i = 1 then (ν.half w : ℂ)⁻¹ else 1,
      fun n => ?_⟩
    change (ν.diagonal (w ^ n)).val i i = _
    rw [diagonal_entries, Matrix.diagonal_apply_eq, map_pow, Complex.ofReal_pow]
    split_ifs <;> simp
  · left
    intro n
    change (ν.diagonal (w ^ n)).val i j = 0
    rw [diagonal_entries, Matrix.diagonal_apply_ne _ h]

private lemma torus_semisimple (ν : WeilNorm W) {ψ : AHom k W N} (hψ : AlgebraicA ψ)
    (w : W) : Module.End.IsSemisimple (Matrix.toLin' (torusHom ν ψ w).val) := by
  classical
  let A := (torusHom ν ψ w).val
  have hs : ∀ i j, ∃ s : Finset ℂ, ∀ q : ℂ[X], (∀ a ∈ s, q.eval a = 0) →
      (aeval A q) i j = 0 := by
    intro i j
    obtain ⟨p, hp⟩ := torus_entry ν hψ i j
    obtain ⟨s, hs⟩ := finite_ratios (fun n : ℕ => jointEntries 1 (ν.diagonal (w ^ n)))
      (torus_ratios ν w) p 1
    refine ⟨s, fun q hq => ?_⟩
    rw [aeval_eq_sum_range, Matrix.sum_apply]
    simpa only [Matrix.smul_apply, smul_eq_mul, one_pow, mul_one, ← hp, map_pow (torusHom ν ψ),
      Units.val_pow_eq_pow_val, A] using hs q hq
  choose s hs using hs
  let t := Finset.univ.biUnion fun i => Finset.univ.biUnion (s i)
  let Q : ℂ[X] := ∏ a ∈ t, (X - C a)
  have hsep : Q.Separable :=
    (separable_prod_X_sub_C_iff' (f := id) (s := t)).mpr fun _ _ _ _ h => h
  have hQ : aeval A Q = 0 := by
    ext i j
    apply hs i j Q
    intro a ha
    have hat : a ∈ t := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩⟩
    rw [show Q = ∏ b ∈ t, (X - C b) from rfl, eval_prod]
    exact Finset.prod_eq_zero hat (by simp)
  change Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  rw [aeval_algHom_apply, hQ, map_zero]

private lemma torus_continuous (ν : WeilNorm W) {ψ : AHom k W N} (hψ : AlgebraicA ψ) :
    Continuous (torusHom ν ψ) := by
  have he : Continuous (fun w => jointEntries 1 (ν.diagonal w)) := by
    apply continuous_pi
    rintro ⟨b, i, j⟩
    cases b
    · exact continuous_const (y := entries 1 (i, j))
    change Continuous fun w => (ν.diagonal w).val i j
    simp only [diagonal_entries, Matrix.diagonal_apply]
    have hc : Continuous fun w => (ν.half w : ℂ) := Complex.continuous_ofReal.comp ν.half.continuous
    have hi := hc.inv₀ (fun w => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
    split_ifs <;> first | exact hc | exact hi | exact continuous_const
  have hv : Continuous fun w => (torusHom ν ψ w).val := by
    apply continuous_matrix
    intro i j
    obtain ⟨p, hp⟩ := torus_entry ν hψ i j
    simp_rw [hp]
    exact (MvPolynomial.continuous_eval p).comp he
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simpa only [Function.comp_def, map_inv] using hv.comp (continuous_inv : Continuous (Inv.inv : W → W))

private lemma associated_algebraic (ν : WeilNorm W) {ψ : AHom k W N} (hψ : AlgebraicA ψ) :
    AlgebraicL (associatedHom ν ψ) := by
  intro i j
  obtain ⟨p, hp⟩ := hψ i j
  let f : Bool × Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℂ := fun x =>
    if x.1 then MvPolynomial.C (entries 1 x.2) else MvPolynomial.X x.2
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C f p, fun d => ?_⟩
  have hd : weilProj k W (deligneIn k W d) = 1 := by cases k <;> rfl
  have hf : (fun x => MvPolynomial.eval (entries d) (f x)) = jointEntries d 1 := by
    funext ⟨b, x⟩
    cases b <;> simp [f, jointEntries]
  have hc : (MvPolynomial.eval (entries d)).comp MvPolynomial.C = RingHom.id ℂ := by
    apply RingHom.ext
    intro c
    simp
  change (ψ (deligneIn k W d, ν.diagonal (weilProj k W (deligneIn k W d)))).val i j = _
  rw [hd, map_one, hp, MvPolynomial.eval_eval₂, hc, hf, MvPolynomial.eval₂_id]

/-- The associated homomorphism satisfies all the L-parameter conditions even
without using the boundedness of the Weil image of the original representation. -/
theorem isL_associatedHom (ν : WeilNorm W) {ψ : AHom k W N} (hψ : IsRepresentation ψ) :
    IsL (associatedHom ν ψ) := by
  obtain ⟨hss, hcont, halg⟩ := hψ
  have hw : lWeil (associatedHom ν ψ) = fun w => aWeil ψ w * torusHom ν ψ w := by
    funext w
    have h : weilProj k W (weilIn k W w) = w := by cases k <;> rfl
    change ψ (weilIn k W w, ν.diagonal (weilProj k W (weilIn k W w))) =
      ψ (weilIn k W w, 1) * ψ (1, ν.diagonal w)
    rw [h, ← map_mul]
    simp
  refine ⟨?_, ?_, associated_algebraic ν halg⟩ <;> rw [hw]
  · intro w
    have hcomm : Commute (aWeil ψ w) (torusHom ν ψ w) := by
      have h : Commute ((weilIn k W w, 1) : ASource k W) (1, ν.diagonal w) := by
        simp [Commute, SemiconjBy]
      exact h.map ψ
    have hm := hcomm.map (Units.coeHom (Matrix (Fin N) (Fin N) ℂ))
    change Module.End.IsSemisimple
      (Matrix.toLinAlgEquiv' ((aWeil ψ w).val * (torusHom ν ψ w).val))
    rw [map_mul]
    exact Module.End.IsSemisimple.mul_of_commute (hm.map Matrix.toLinAlgEquiv')
      (hss w) (torus_semisimple ν halg w)
  · exact hcont.mul (torus_continuous ν halg)

/-- The diagonal substitution determines a unique map on conjugacy classes. -/
theorem associatedL (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] (N : ℕ) (ν : WeilNorm W) : AssociatedLStatement k W N ν := by
  have h : ∀ ψ : ARep k W N, IsL (associatedHom ν ψ.val) :=
    fun ψ => isL_associatedHom ν ψ.property.1
  refine ⟨associatedClass ν h, fun ψ => ⟨h ψ, rfl⟩, ?_⟩
  intro f hf
  funext c
  refine Quotient.inductionOn c ?_
  intro ψ
  obtain ⟨_, hψ⟩ := hf ψ
  exact hψ

end Langlands.Endoscopy.Parameter
