import Langlands.Endoscopy.Tempered.ClassicalMatrixWeilStatement
import Langlands.Endoscopy.Tempered.MatrixWeilDataProof
import Langlands.Endoscopy.Tempered.LieDimensionProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines
open scoped _root_.Matrix

namespace SmallUnitary
open UnitaryRegular TraceCartan Shimura.KottwitzDual
variable {F : Type} [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))]

private abbrev E := Extension a
private abbrev L (n : ℕ) := ↥(lieSpace a n)
private def τ : E a := ⟨0,1⟩

omit [CharZero F] [Fact (¬ IsSquare (a : F))] in
private theorem nz : τ a ≠ 0 := fun hz => one_ne_zero (congrArg QuadraticAlgebra.im hz : (1 : F) = 0)

omit [CharZero F] in
private theorem anti (X : L a 1) : conjugation a (X.val 0 0) = -X.val 0 0 := by
  have h : InLie (conjugation a) X.val := X.property
  apply eq_neg_of_add_eq_zero_left
  simpa [InLie, Matrix.mul_apply, signedAntidiagonal, show Fin.rev (0 : Fin 1) = 0 from rfl]
    using congrArg (fun M => M 0 0) h

private def block (x y : E a) : Matrix (Fin 2) (Fin 2) (E a) :=
  !![(x + y)/2, (x - y)/2 / τ a; (x - y)/2 * τ a, (x + y)/2]

omit [CharZero F] in
private theorem block_mem (X Y : L a 1) : block a (X.val 0 0) (Y.val 0 0) ∈ lieSpace a 2 := by
  have ht : conjugation a (τ a) = -τ a := by change star _ = _; ext <;> simp [τ]
  have h2 : conjugation a 2 = 2 := by rw [one_add_one_eq_two.symm, map_add, map_one]
  change InLie _ _
  unfold InLie
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, signedAntidiagonal, Fin.sum_univ_two, block,
      show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl,
      anti, ht, h2] <;> ring

omit [CharZero F] in
private def embed : L a 1 × L a 1 →ₗ[F] L a 2 where
  toFun x := ⟨block a (x.1.val 0 0) (x.2.val 0 0), block_mem a x.1 x.2⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [block] <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [block] <;> simp only [Algebra.smul_def] <;> ring

private theorem block_pair (x y z w : E a) :
    Matrix.trace (block a x y * block a z w) = x*z+y*w := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, block]
  have := nz a
  field_simp
  ring

private theorem preserves (X Y : L a 1 × L a 1) :
    lieTrace a 2 (embed a X) (embed a Y) =
      lieTrace a 1 X.1 Y.1 + lieTrace a 1 X.2 Y.2 := by
  change Algebra.trace F (Extension a) (Matrix.trace
    (block a (X.1.val 0 0) (X.2.val 0 0) * block a (Y.1.val 0 0) (Y.2.val 0 0))) / 2 = _
  rw [block_pair, map_add, add_div]
  simp [lieTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply]

end SmallUnitary

namespace ClassicalTriple
variable {F V V₁ V₂ : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  {β : LinearMap.BilinForm F V} {β₁ : LinearMap.BilinForm F V₁} {β₂ : LinearMap.BilinForm F V₂}
  {C C₁ C₂ : CartanLines F}

private theorem ingredients (h : ClassicalTriple β β₁ β₂ C C₁ C₂) :
    Endoscopic C C₁ C₂ ∧ MatrixTrace β C ∧ MatrixTrace β₁ C₁ ∧ MatrixTrace β₂ C₂ := by
  cases h with
  | splitPair b m n => exact ⟨.splitPair m n, .split b _, .split b m, .split b n⟩
  | symplectic m n a => exact ⟨.symplectic m n a, .split .sp _, .split .sp m, .even n a⟩
  | orthogonal m n a b c h => exact ⟨.orthogonal m n a b c h, .even _ a, .even m b, .even n c⟩
  | emptyRight m a => exact ⟨.emptyRight m a, .even m a, .even m a, .split .sp 0⟩
  | emptyLeft m a => exact ⟨.emptyLeft m a, .even m a, .split .sp 0, .even m a⟩
  | unitaryPair m n a => exact ⟨.unitaryPair m n a, .unitary a _, .unitary a m, .unitary a n⟩

private theorem alternatives [CharZero F] (h : ClassicalTriple β β₁ β₂ C C₁ C₂) :
    3 * (C.trivial + C.quadratic + C.middle) ≤ Module.finrank F V ∨
    ∃ j : V₁ × V₂ →ₗ[F] V, ∀ x y, β (j x) (j y) = β₁ x.1 y.1 + β₂ x.2 y.2 := by
  obtain ⟨hsp, hodd, heven, hunit⟩ := lieDimension F
  have hs (b : SplitBC.Family) (n : ℕ) : 3 * n ≤ Module.finrank F (SplitBC.lieSpace b n F) := by
    have hx : 3 * n ≤ n * (2*n+1) := by cases n <;> nlinarith
    exact hx.trans (by cases b; exact hsp n; exact hodd n)
  cases h with
  | splitPair b m n => exact Or.inl (hs b _)
  | symplectic m n a => exact Or.inl (hs .sp _)
  | orthogonal m n a b c h =>
    left
    simp only [evenSO, add_zero]
    exact le_trans (by nlinarith) (heven (m+n+1) a)
  | emptyRight m a =>
    right
    refine ⟨LinearMap.fst F _ _, fun x y => ?_⟩
    have hz : x.2 = 0 := Subtype.ext (by ext i j : 1; exact Fin.elim0 i)
    simp [hz]
  | emptyLeft m a =>
    right
    refine ⟨LinearMap.snd F _ _, fun x y => ?_⟩
    have hz : x.1 = 0 := Subtype.ext (by ext i j : 1; exact Fin.elim0 i)
    simp [hz]
  | unitaryPair m n a =>
    by_cases hm : m = 0
    · subst m
      rw [zero_add]
      right
      refine ⟨LinearMap.snd F _ _, fun x y => ?_⟩
      have hz : x.1 = 0 := Subtype.ext (by ext i j : 1; exact Fin.elim0 i)
      simp [hz]
    by_cases hn : n = 0
    · subst n
      right
      refine ⟨LinearMap.fst F _ _, fun x y => ?_⟩
      have hz : x.2 = 0 := Subtype.ext (by ext i j : 1; exact Fin.elim0 i)
      simp [hz]
    by_cases hl : 3 ≤ m + n
    · left
      have he : (m+n)/2 + (m+n)/2 + (m+n)%2 = m+n := by omega
      simp only [CartanLines.unitary, he]
      exact le_trans (Nat.mul_le_mul_right _ hl) (hunit a (m+n))
    have hm' : m = 1 := by omega
    have hn' : n = 1 := by omega
    subst m n
    exact Or.inr ⟨SmallUnitary.embed a, SmallUnitary.preserves a⟩

end ClassicalTriple

open ToralEmbedding

theorem classicalMatrixWeil : ClassicalMatrixWeilStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ V V' V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' β₁ β₂ C C₁ C₂ h e he Δw Δspl hΔ hwh
  obtain ⟨hC,hG,h₁,h₂⟩ := h.ingredients
  rcases h.alternatives with hdim | ⟨j,hj⟩
  · exact matrixWeilData T ψ μ β β' β₁ β₂ C C₁ C₂ hC hG h₁ h₂ e he hdim Δw Δspl hΔ hwh
  obtain ⟨z,_,_,hu,hw⟩ := product (triangle h₁) (triangle h₂) e he
  let ι := (j.comp e.toLinearMap).comp (z.toLinearMap.comp (LinearMap.inl F.Carrier _ _))
  have hι (s t) : β (ι s) (ι t) = β' (z (s,0,0)) (z (t,0,0)) := by
    rw [he]; exact hj _ _
  obtain ⟨D,hK,h₃,h₄,h₅,ht,ht',hs',hq,hq',ho,_⟩ :=
    traceWeilData T ψ μ β β' β₁ β₂ C C₁ C₂ hC hG h₁ h₂ e he z ι hu hw hι Δw Δspl hΔ hwh
  exact ⟨D,hK,h₃,h₄,h₅,ht,ht',hs',hq,hq',ho⟩

end Langlands.Endoscopy.Tempered
