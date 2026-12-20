import Langlands.Endoscopy.Tempered.TraceCartanStatement
import Langlands.Endoscopy.Tempered.TriangularWeilProof
import Langlands.Endoscopy.Tempered.ClassicalTateProof

noncomputable section

namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta Theta.WeilIndex.Internal
open CartanLines
namespace TraceCartan
variable {F : Type} [Field F] [CharZero F] {a : Fˣ} {s k z m : ℕ}

omit [CharZero F] in
theorem trace_apply (x : Extension a) : Algebra.trace F (Extension a) x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (a : F) 0), Matrix.trace,
    Fin.sum_univ_two, Algebra.leftMulMatrix_apply]
  have hb : QuadraticAlgebra.basis (a : F) 0 1 = ⟨0,1⟩ := by
    ext <;> simp [QuadraticAlgebra.basis]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    QuadraticAlgebra.basis_apply_zero, hb, QuadraticAlgebra.basis_repr_apply]
  simp [two_mul]

private theorem re_zero (x : TraceZero a) : x.val.re = 0 := by
  have h := LinearMap.mem_ker.mp x.property
  rw [trace_apply] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private def imaginary (a : Fˣ) (y : F) : TraceZero a :=
  ⟨⟨0,y⟩, LinearMap.mem_ker.mpr (by rw [trace_apply]; exact mul_zero _)⟩

private abbrev Index (s k z m : ℕ) := Fin s ⊕ Fin k ⊕ Fin k ⊕ Fin z ⊕ Fin m

private def coords (a : Fˣ) (s k z m : ℕ) : Blocks a s k z m ≃ₗ[F] (Index s k z m → F) where
  toFun x := Sum.elim x.1 (Sum.elim (fun i => (x.2.1 i).re)
    (Sum.elim (fun i => (x.2.1 i).im) (Sum.elim (fun i => (x.2.2.1 i).val.im)
    (fun i => (x.2.2.2 i).val.im))))
  invFun y := (fun i => y (.inl i), fun i => ⟨y (.inr (.inl i)), y (.inr (.inr (.inl i)))⟩,
    fun i => imaginary a (y (.inr (.inr (.inr (.inl i))))),
    fun i => imaginary a (y (.inr (.inr (.inr (.inr i))))))
  left_inv x := by
    ext i <;> first | rfl | exact (re_zero _).symm
  right_inv y := by
    funext i
    rcases i with i | i | i | i | i <;> rfl
  map_add' x y := by
    funext i
    rcases i with i | i | i | i | i <;> rfl
  map_smul' r x := by
    funext i
    rcases i with i | i | i | i | i <;> rfl

private def coeff (a : Fˣ) : Index s k z m → Fˣ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => a)
    (Sum.elim (fun _ => a) (fun _ => CartanLines.half a))))

private theorem diagonal (x : Blocks a s k z m) : pairing a x x / 2 =
    ∑ i : Index s k z m, (coeff a i : F) * coords a s k z m x i ^ 2 := by
  have ce : coords a s k z m x = Sum.elim x.1 (Sum.elim (fun i => (x.2.1 i).re)
      (Sum.elim (fun i => (x.2.1 i).im) (Sum.elim (fun i => (x.2.2.1 i).val.im)
      (fun i => (x.2.2.2 i).val.im)))) := rfl
  simp only [pairing, trace_apply, QuadraticAlgebra.re_mul, re_zero, zero_mul, zero_add,
    Fintype.sum_sum_type, coeff, ce, Sum.elim_inl, Sum.elim_inr,
    Units.val_one, one_mul, CartanLines.half, Units.val_div_eq_div_val, Units.val_mk0,
    pow_two, mul_assoc]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  ring

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V] (ψ : UnitaryAdditiveCharacter F)

private theorem evaluation (β : LinearMap.BilinForm F V) (C : CartanLines F) (h : Realizes β C) :
    IsCharacterOfSecondDegree (halfDiagonal ψ β) ∧
      weilIndex (halfDiagonal ψ β) = gammaProduct ψ C := by
  cases h with
  | blocks a s k z m e hs hn hu hw ht =>
    let := moduleTopology F (Blocks a s k z m)
    refine ⟨Triangular.secondDegree ψ β hs hn, ?_⟩
    rw [(triangularWeil ψ β e hs hn hu hw).2.2]
    have d (x : Blocks a s k z m) : Triangular.toralPart β e x x / 2 =
        ∑ i, (coeff a i : F) * linearEquivToContinuousAddEquiv (coords a s k z m) x i ^ 2 := by
      change β (e (x,0,0)) (e (x,0,0)) / 2 = _
      rw [ht]
      exact diagonal x
    rw [diagonal_index ψ _ _ _ d]
    simp only [Fintype.prod_sum_type, coeff, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, UnitaryAdditiveCharacter.scale_one, gammaProduct, pow_add]
    ring

omit [CharZero F] in
private theorem index_sum {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁] [TopologicalSpace V₁]
    [IsModuleTopology F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂] [TopologicalSpace V₂]
    [IsModuleTopology F V₂]
    (β : LinearMap.BilinForm F V) (β₁ : LinearMap.BilinForm F V₁) (β₂ : LinearMap.BilinForm F V₂)
    (h₁ : IsCharacterOfSecondDegree (halfDiagonal ψ β₁))
    (h₂ : IsCharacterOfSecondDegree (halfDiagonal ψ β₂))
    (e : V ≃ₜ+ V₁ × V₂) (h : ∀ x, β x x = β₁ (e x).1 (e x).1 + β₂ (e x).2 (e x).2) :
    weilIndex (halfDiagonal ψ β) =
      weilIndex (halfDiagonal ψ β₁) * weilIndex (halfDiagonal ψ β₂) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  have := IsModuleTopology.isTopologicalAddGroup F V₁
  have := locallyCompactSpace_of_finiteDimensional F V₁
  have := secondCountableTopology_of_finiteDimensional F V₁
  have := compactOpenExhaustion_of_finiteDimensional F V₁
  have := t2Space_of_finiteDimensional F V₁
  have := IsModuleTopology.isTopologicalAddGroup F V₂
  have := locallyCompactSpace_of_finiteDimensional F V₂
  have := secondCountableTopology_of_finiteDimensional F V₂
  have := compactOpenExhaustion_of_finiteDimensional F V₂
  have := t2Space_of_finiteDimensional F V₂
  have : CompactOpenExhaustion (V₁ × V₂) := CompactOpenExhaustion.prod
  rw [← weilIndex_prod h₁ h₂, ← weilIndex_comp_addEquiv (h₁.prod h₂) e]
  congr 1
  funext x
  simp only [halfDiagonal, h, add_div, AddChar.map_add_eq_mul]

end TraceCartan
open TraceCartan

theorem traceCartan : TraceCartanStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ
  constructor
  · intro V _ _ _ _ _ β C h
    exact (evaluation ψ β C h).2
  intro V V' V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' β₁ β₂ C C₁ C₂ h hC h₁ h₂ e he Δw Δopp hn hΔ
  obtain ⟨hf₁, hg₁⟩ := evaluation ψ β₁ C₁ h₁
  obtain ⟨hf₂, hg₂⟩ := evaluation ψ β₂ C₂ h₂
  have ht := (classicalTate T ψ μ).1
  rw [normalizedNilpotentFactor, mul_one, hΔ, mul_div_cancel_right₀ _ hn, ht, ht, ht,
    fourierTransferFactor, (evaluation ψ β C hC).2, index_sum ψ β' β₁ β₂ hf₁ hf₂ e he,
    hg₁, hg₂, div_mul_div_comm, multiplicative ψ C C₁ C₂ h, mul_mul_mul_comm, div_self]
  exact mul_ne_zero (mul_ne_zero (gammaProduct_ne _ _) (gammaProduct_ne _ _))
    (mul_ne_zero (epsilonProduct_ne _ _) (epsilonProduct_ne _ _))

end Langlands.Endoscopy.Tempered
