import Langlands.Endoscopy.Classification.IndexParameter
import Langlands.Endoscopy.Parameter.ParityMatrix
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Matrix Polynomial
universe u

namespace IndexParameter
variable {W : Type u} [Group W] [TopologicalSpace W] {N : ℕ}

private theorem positive {Γ : Type u} [Group Γ] (D : ConjugationData Γ) :
    HasParity D (1 : Γ →* ComplexGL N) 1 := by
  apply (parityMatrix _ D _ _ _).mpr
  exact ⟨Or.inl rfl, 1, by simp, by simp⟩

private theorem negative {Γ : Type u} [Group Γ] (D : ConjugationData Γ) (h : Even N) :
    HasParity D (1 : Γ →* ComplexGL N) (-1) := by
  obtain ⟨n, rfl⟩ := h
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let f := reindexAlgEquiv ℂ ℂ e
  let A := f (J (Fin n) ℂ)
  have hh : A * -A = 1 := by
    rw [Matrix.mul_neg, show A * A = -1 by
      change f _ * f _ = _
      rw [← map_mul, J_squared, map_neg, map_one], neg_neg]
  have ht : Aᵀ = -A := by
    change (reindex e e (J (Fin n) ℂ))ᵀ = -f _
    rw [transpose_reindex, J_transpose, ← map_neg]
    rfl
  let g : ComplexGL (n+n) := ⟨A,-A,hh,by rwa [Matrix.neg_mul, ← Matrix.mul_neg]⟩
  apply (parityMatrix _ D _ _ _).mpr
  refine ⟨Or.inr rfl, g, by simp, ?_⟩
  simpa [g] using ht

private theorem finish (G : Index (Quadratic W)) (ρ : G.Weil →* ComplexGL G.degree)
    (hc : Continuous ρ) (hf : (Set.range ρ).Finite) (hi : ∀ w, ρ w ^ 2 = 1)
    (fit : G.Fits (ρ.comp ((weilProj nonarchimedean G.Weil).comp (MonoidHom.fst _ _)))) :
    ∃ ψ : G.Param, G.Tempered ψ ∧ swapClass ψ.val = ψ.val := by
  let τ : AHom nonarchimedean G.Weil G.degree :=
    ρ.comp ((weilProj nonarchimedean G.Weil).comp (MonoidHom.fst _ _))
  have ha : IsA τ := by
    refine ⟨⟨?_, hc, ?_⟩, ?_⟩
    · intro w
      have hw : toLin' (ρ w).val ^ 2 = 1 := by
        change (toLinAlgEquiv' (ρ w).val) ^ 2 = 1
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hi, Units.val_one, map_one]
      apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
        (separable_X_pow_sub_C (n := 2) (1 : ℂ) (by norm_num) one_ne_zero).squarefree
      change aeval (toLin' (ρ w).val) _ = 0
      simp [hw]
    · intro i j
      exact ⟨MvPolynomial.C ((ρ 1).val i j), fun _ _ => (MvPolynomial.eval_C _).symm⟩
    · change IsCompact (closure (Set.range ρ))
      rw [hf.isClosed.closure_eq]
      exact hf.isCompact
  let R : ARep nonarchimedean G.Weil G.degree := ⟨τ, ha⟩
  exact ⟨⟨aClassOf R, R, rfl, fit⟩, ⟨R, rfl, fun _ => map_one ρ⟩, rfl⟩

private theorem trivial (G : Index (Quadratic W)) (h : G.Fits 1) :
    ∃ ψ : G.Param, G.Tempered ψ ∧ swapClass ψ.val = ψ.val :=
  finish G 1 continuous_const Set.finite_range_const (fun _ => by simp) h

private theorem detTrivial {Γ : Type u} [Group Γ] :
    GeneralLinearGroup.det.comp (1 : Γ →* ComplexGL N) = 1 :=
  MonoidHom.ext fun _ => map_one (GeneralLinearGroup.det : ComplexGL N →* ℂˣ)

private def diagLine (i : Fin N) : ℂˣ →* ComplexGL N where
  toFun z :=
    ⟨diagonal fun j => if j = i then (z : ℂ) else 1,
     diagonal fun j => if j = i then (↑(z⁻¹) : ℂ) else 1,
     by rw [diagonal_mul_diagonal]; ext a b; by_cases h : a = i <;> simp [diagonal_apply, h, one_apply],
     by rw [diagonal_mul_diagonal]; ext a b; by_cases h : a = i <;> simp [diagonal_apply, h, one_apply]⟩
  map_one' := by apply Units.ext; simp
  map_mul' x y := by
    apply Units.ext
    change diagonal (fun j => if j = i then (↑(x*y) : ℂ) else 1) =
      diagonal (fun j => if j = i then (x : ℂ) else 1) *
      diagonal (fun j => if j = i then (y : ℂ) else 1)
    rw [diagonal_mul_diagonal]
    congr 1
    funext a
    by_cases h : a = i <;> simp [h]

private theorem evenO (n : ℕ) (q : Quadratic W) (h : n = 0 → some q = none) :
    let G := Index.evenO n (some q) h
    ∃ ψ : G.Param, G.Tempered ψ ∧ swapClass ψ.val = ψ.val := by
  have hn : n ≠ 0 := fun e => by have := h e; contradiction
  let i : Fin (2*n) := ⟨0,by omega⟩
  have hc : Continuous (diagLine i) := by
    apply Units.continuous_iff.mpr
    constructor
    · exact (continuous_pi fun j => by
        by_cases hj : j = i
        · simp only [hj, ↓reduceIte]; exact Units.continuous_val
        · simp only [hj, ↓reduceIte]; exact continuous_const).matrix_diagonal
    · exact (continuous_pi fun j => by
        by_cases hj : j = i
        · simp only [hj, ↓reduceIte]; exact Units.continuous_coe_inv
        · simp only [hj, ↓reduceIte]; exact continuous_const).matrix_diagonal
  have hf : (Set.range q.val).Finite := by
    apply (Set.finite_singleton (1 : ℂˣ) |>.insert (-1)).subset
    rintro _ ⟨w, rfl⟩
    have hw : (q.val w : ℂ)^2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, q.property.2.2, Units.val_one]
    rcases sq_eq_one_iff.mp hw with h₁|h₁
    · exact Or.inr (Units.ext h₁)
    · exact Or.inl (Units.ext h₁)
  let ρ := (diagLine i).comp q.val
  have hi (w) : ρ w ^ 2 = 1 := by
    rw [MonoidHom.comp_apply, ← map_pow, q.property.2.2, map_one]
  refine finish (.evenO n (some q) h) ρ (hc.comp q.property.1)
    (Set.range_comp (diagLine i) q.val ▸ hf.image _) hi ?_
  constructor
  · apply (parityMatrix _ _ _ _ _).mpr
    refine ⟨Or.inl rfl, 1, ?_, ?_⟩
    · intro g
      change (ρ g.1.1).valᵀ * 1 * (ρ g.1.1).val = 1
      have ht : (ρ g.1.1).valᵀ = (ρ g.1.1).val := diagonal_transpose _
      rw [ht, Matrix.mul_one, ← Units.val_mul, ← sq, hi, Units.val_one]
    · simp [ConjugationData.untwisted]
      change 1 = (ρ 1).val
      rw [map_one, Units.val_one]
  · ext g : 1
    apply Units.ext
    change (diagonal (fun j => if j = i then (q.val g.1.1 : ℂ) else 1)).det = _
    rw [det_diagonal]
    simp [discriminant, weilProj]

end IndexParameter

theorem indexParameter : IndexParameterStatement.{u} := by
  intro W _ _ G
  cases G with
  | oddSO n =>
    apply IndexParameter.trivial
    exact ⟨IndexParameter.negative _ (by simp), IndexParameter.detTrivial⟩
  | sp n =>
    apply IndexParameter.trivial
    exact ⟨IndexParameter.positive _, IndexParameter.detTrivial⟩
  | evenO n η h =>
    cases η with
    | none =>
      apply IndexParameter.trivial
      exact ⟨IndexParameter.positive _, IndexParameter.detTrivial⟩
    | some q => exact IndexParameter.evenO n q h
  | unitary q n =>
    apply IndexParameter.trivial
    change ForUnitary (quadraticAction q) n 1
    unfold ForUnitary
    rcases Nat.even_or_odd (n-1) with h | h
    · rw [h.neg_one_pow]
      exact IndexParameter.positive _
    · rw [h.neg_one_pow]
      exact IndexParameter.negative _ (by rw [Nat.even_iff]; rw [Nat.odd_iff] at h; omega)

end Langlands.Endoscopy.Classification
