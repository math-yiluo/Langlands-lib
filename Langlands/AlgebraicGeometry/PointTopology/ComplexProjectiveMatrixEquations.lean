import Langlands.AlgebraicGeometry.PointTopology.ProjectiveRankOneMatrices
import Mathlib.RingTheory.Nullstellensatz

/-! # Real polynomial equations for the projective matrix model -/

noncomputable section

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointTopology

section PolynomialFunctions

variable {ι : Type*}

private def HasRealPolynomialCoordinates (f : (ι → ℝ) → ℂ) : Prop :=
  ∃ P Q : MvPolynomial ι ℝ, (∀ x, (f x).re = eval x P) ∧ (∀ x, (f x).im = eval x Q)

private theorem HasRealPolynomialCoordinates.const (c : ℂ) :
    HasRealPolynomialCoordinates (fun _ : ι → ℝ => c) :=
  ⟨C c.re, C c.im, fun _ => (eval_C _).symm, fun _ => (eval_C _).symm⟩

private theorem HasRealPolynomialCoordinates.add {f g : (ι → ℝ) → ℂ}
    (hf : HasRealPolynomialCoordinates f) (hg : HasRealPolynomialCoordinates g) :
    HasRealPolynomialCoordinates (fun x => f x + g x) := by
  obtain ⟨P, Q, hP, hQ⟩ := hf
  obtain ⟨S, T, hS, hT⟩ := hg
  exact ⟨P + S, Q + T, fun x => by simp only [Complex.add_re, map_add, hP, hS],
    fun x => by simp only [Complex.add_im, map_add, hQ, hT]⟩

private theorem HasRealPolynomialCoordinates.sub {f g : (ι → ℝ) → ℂ}
    (hf : HasRealPolynomialCoordinates f) (hg : HasRealPolynomialCoordinates g) :
    HasRealPolynomialCoordinates (fun x => f x - g x) := by
  obtain ⟨P, Q, hP, hQ⟩ := hf
  obtain ⟨S, T, hS, hT⟩ := hg
  exact ⟨P - S, Q - T, fun x => by simp only [Complex.sub_re, map_sub, hP, hS],
    fun x => by simp only [Complex.sub_im, map_sub, hQ, hT]⟩

private theorem HasRealPolynomialCoordinates.mul {f g : (ι → ℝ) → ℂ}
    (hf : HasRealPolynomialCoordinates f) (hg : HasRealPolynomialCoordinates g) :
    HasRealPolynomialCoordinates (fun x => f x * g x) := by
  obtain ⟨P, Q, hP, hQ⟩ := hf
  obtain ⟨S, T, hS, hT⟩ := hg
  exact ⟨P * S - Q * T, P * T + Q * S,
    fun x => by simp only [Complex.mul_re, map_sub, map_mul, hP, hQ, hS, hT],
    fun x => by simp only [Complex.mul_im, map_add, map_mul, hP, hQ, hS, hT]⟩

private theorem HasRealPolynomialCoordinates.star {f : (ι → ℝ) → ℂ}
    (hf : HasRealPolynomialCoordinates f) : HasRealPolynomialCoordinates (fun x => star (f x)) := by
  obtain ⟨P, Q, hP, hQ⟩ := hf
  exact ⟨P, -Q, fun x => by simp only [Complex.star_def, Complex.conj_re, hP],
    fun x => by simp only [Complex.star_def, Complex.conj_im, map_neg, hQ]⟩

private theorem HasRealPolynomialCoordinates.sum {α : Type*} (s : Finset α)
    (f : α → (ι → ℝ) → ℂ) (h : ∀ i, HasRealPolynomialCoordinates (f i)) :
    HasRealPolynomialCoordinates (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using HasRealPolynomialCoordinates.const (ι := ι) 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem HasRealPolynomialCoordinates.eval {V : Type*}
    (z : V → (ι → ℝ) → ℂ) (hz : ∀ i, HasRealPolynomialCoordinates (z i))
    (F : MvPolynomial V ℂ) :
    HasRealPolynomialCoordinates (fun x => MvPolynomial.eval (fun i => z i x) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using HasRealPolynomialCoordinates.const (ι := ι) c
  | add F G hF hG => simpa only [map_add] using hF.add hG
  | mul_X F i hF => simpa only [map_mul, eval_X] using hF.mul (hz i)

private def IsRealZeroLocus (S : Set (ι → ℝ)) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℝ), MvPolynomial.zeroLocus ℝ I = S

private theorem HasRealPolynomialCoordinates.zeroSet {f : (ι → ℝ) → ℂ}
    (hf : HasRealPolynomialCoordinates f) : IsRealZeroLocus {x | f x = 0} := by
  obtain ⟨P, Q, hP, hQ⟩ := hf
  refine ⟨Ideal.span {P, Q}, ?_⟩
  ext x
  change (∀ p ∈ Ideal.span {P, Q}, MvPolynomial.eval x p = 0) ↔ f x = 0
  constructor
  · intro hx
    apply Complex.ext
    · exact (hP x).trans (hx P (Ideal.subset_span (by simp)))
    · exact (hQ x).trans (hx Q (Ideal.subset_span (by simp)))
  · intro hx
    have hker : Ideal.span {P, Q} ≤ RingHom.ker (MvPolynomial.eval x) := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact (hP x).symm.trans (by simp [hx])
      · rw [Set.mem_singleton_iff.mp hp]
        exact (hQ x).symm.trans (by simp [hx])
    exact fun p hp => hker hp

private theorem isRealZeroLocus_iInter {κ : Type*} (S : κ → Set (ι → ℝ))
    (hS : ∀ t, IsRealZeroLocus (S t)) : IsRealZeroLocus (⋂ t, S t) := by
  choose I hI using hS
  refine ⟨⨆ t, I t, ?_⟩
  ext x
  simp only [← hI, Set.mem_iInter, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  change ((⨆ t, I t) ≤ RingHom.ker (eval x)) ↔ ∀ t, I t ≤ RingHom.ker (eval x)
  exact iSup_le_iff

private theorem isRealZeroLocus_inter {S T : Set (ι → ℝ)} (hS : IsRealZeroLocus S)
    (hT : IsRealZeroLocus T) : IsRealZeroLocus (S ∩ T) := by
  obtain ⟨I, rfl⟩ := hS
  obtain ⟨J, rfl⟩ := hT
  refine ⟨I ⊔ J, ?_⟩
  ext x
  change (I ⊔ J ≤ RingHom.ker (eval x)) ↔
    (I ≤ RingHom.ker (eval x)) ∧ (J ≤ RingHom.ker (eval x))
  exact sup_le_iff

end PolynomialFunctions

variable {V : Type*} [Fintype V]

/-- The real and imaginary coordinates of the entries of a matrix. -/
abbrev ComplexMatrixCoordinate (V : Type*) := V × V × Bool

local notation "RealCoordinates" => (ComplexMatrixCoordinate V → ℝ)

/-- A complex matrix read from real and imaginary coordinate functions. -/
def complexMatrixOfRealCoordinates (x : RealCoordinates) : Matrix V V ℂ :=
  fun i j => Complex.equivRealProdCLM.symm (x (i, j, false), x (i, j, true))

/-- Entrywise real and imaginary parts are a homeomorphism with the real coordinate space. -/
def complexMatrixRealCoordinatesHomeomorph : Matrix V V ℂ ≃ₜ RealCoordinates where
  toFun M := fun ⟨i, j, b⟩ => if b then (M i j).im else (M i j).re
  invFun := complexMatrixOfRealCoordinates
  left_inv M := by
    apply Matrix.ext
    intro i j
    change Complex.equivRealProdCLM.symm ((M i j).re, (M i j).im) = M i j
    exact Complex.equivRealProdCLM.symm_apply_apply _
  right_inv x := by
    funext a
    obtain ⟨i, j, b⟩ := a
    have h := Complex.equivRealProdCLM.apply_symm_apply (x (i, j, false), x (i, j, true))
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  continuous_toFun := by
    apply continuous_pi
    rintro ⟨i, j, b⟩
    cases b
    · exact Complex.continuous_re.comp (continuous_id.matrix_elem i j)
    · exact Complex.continuous_im.comp (continuous_id.matrix_elem i j)
  continuous_invFun := by
    apply continuous_matrix
    intro i j
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply (i, j, false)).prodMk (continuous_apply (i, j, true)))

omit [Fintype V] in
private theorem complexMatrixOfRealCoordinates_polynomial (i j : V) :
    HasRealPolynomialCoordinates (fun x => complexMatrixOfRealCoordinates x i j) := by
  refine ⟨X (i, j, false), X (i, j, true), ?_, ?_⟩
  · intro x
    rw [eval_X]
    exact congrArg Prod.fst
      (Complex.equivRealProdCLM.apply_symm_apply (x (i, j, false), x (i, j, true)))
  · intro x
    rw [eval_X]
    exact congrArg Prod.snd
      (Complex.equivRealProdCLM.apply_symm_apply (x (i, j, false), x (i, j, true)))

private theorem rankOneProjection_realZeroLocus :
    IsRealZeroLocus {x : RealCoordinates | IsRankOneProjection (complexMatrixOfRealCoordinates x)} := by
  let e (i j : V) := fun x : RealCoordinates => complexMatrixOfRealCoordinates x i j
  have he (i j : V) : HasRealPolynomialCoordinates (e i j) := complexMatrixOfRealCoordinates_polynomial i j
  have hH : IsRealZeroLocus (⋂ i, ⋂ j, {x | star (e i j x) - e j i x = 0}) :=
    isRealZeroLocus_iInter _ (fun i => isRealZeroLocus_iInter _ fun j =>
      (((he i j).star).sub (he j i)).zeroSet)
  have hT : IsRealZeroLocus {x | (∑ i, e i i x) - 1 = 0} :=
    ((HasRealPolynomialCoordinates.sum Finset.univ (fun i => e i i) (fun i => he i i)).sub
      (HasRealPolynomialCoordinates.const 1)).zeroSet
  have hM : IsRealZeroLocus (⋂ i, ⋂ j, ⋂ k, ⋂ l, {x | e i k x * e j l x - e i l x * e j k x = 0}) :=
    isRealZeroLocus_iInter _ (fun i => isRealZeroLocus_iInter _ (fun j =>
      isRealZeroLocus_iInter _ (fun k => isRealZeroLocus_iInter _ fun l =>
        (((he i k).mul (he j l)).sub ((he i l).mul (he j k))).zeroSet)))
  convert isRealZeroLocus_inter hH (isRealZeroLocus_inter hT hM) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, sub_eq_zero]
  exact ⟨fun h => ⟨h.hermitian, h.trace, h.minor⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Projection matrices whose columns satisfy a family of complex polynomial equations. -/
def projectiveMatrixColumnLocus (S : Set (MvPolynomial V ℂ)) : Set (Matrix V V ℂ) :=
  {M | IsRankOneProjection M ∧ ∀ j F, F ∈ S → MvPolynomial.eval (fun i => M i j) F = 0}

/-- The column locus is a real polynomial zero locus under the real coordinate homeomorphism. -/
theorem exists_realZeroLocus_projectiveMatrixColumnLocus (S : Set (MvPolynomial V ℂ)) :
    ∃ I : Ideal (MvPolynomial (ComplexMatrixCoordinate V) ℝ),
      MvPolynomial.zeroLocus ℝ I = complexMatrixOfRealCoordinates ⁻¹' projectiveMatrixColumnLocus S := by
  have hC : IsRealZeroLocus
      (⋂ j, ⋂ F : S, {x | MvPolynomial.eval (fun i => complexMatrixOfRealCoordinates x i j) F.1 = 0}) :=
    isRealZeroLocus_iInter _ fun j => isRealZeroLocus_iInter _ fun F =>
      (HasRealPolynomialCoordinates.eval _ (fun i => complexMatrixOfRealCoordinates_polynomial i j)
        F.1).zeroSet
  obtain ⟨I, hI⟩ := isRealZeroLocus_inter (rankOneProjection_realZeroLocus (V := V)) hC
  refine ⟨I, hI.trans ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
    projectiveMatrixColumnLocus]
  constructor
  · rintro ⟨hP, h⟩
    exact ⟨hP, fun j F hF => h j ⟨F, hF⟩⟩
  · rintro ⟨hP, h⟩
    exact ⟨hP, fun j F => h j F.1 F.2⟩

end Langlands.AlgebraicGeometry.PointTopology
