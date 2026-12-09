import Langlands.Representation.Archimedean.MatrixRadialFiniteType
import Langlands.Representation.Archimedean.MatrixRadialSymbolSpecialization

/-! # Monic annihilators for products of matrix radial spectral systems -/

noncomputable section

open Function MvPolynomial

set_option autoImplicit false

namespace Langlands.Archimedean

variable {k B : Type*} [Field k] {n : ℕ}

local notation "Y" => MvPolynomial (Fin n) k
local notation "YB" => MvPolynomial (B × Fin n) k
local notation "q" => (fun j : Fin n => matrixRadialPolynomialSymbol (n := n) k (Fin.val j + 1))

/-- The ideal imposing eigenvalues for the first `n` matrix radial symbols in each block. -/
def matrixProductRadialEigenIdeal (c : B → Fin n → k) : Ideal YB :=
  Ideal.span (Set.range fun j : B × Fin n =>
    rename (Prod.mk j.1) (q j.2 - C (c j.1 j.2)))

/-- Every polynomial in the joint spectral coordinates satisfies a monic polynomial modulo
the equations in all blocks. -/
def MatrixProductRadialAnnihilatorStatement [CharZero k] : Prop :=
  ∀ (c : B → Fin n → k) (p : YB), ∃ a : Polynomial k,
    a.Monic ∧ Polynomial.aeval p a ∈ matrixProductRadialEigenIdeal c

theorem matrixProductRadialAnnihilator [CharZero k] :
    MatrixProductRadialAnnihilatorStatement (B := B) (k := k) (n := n) := by
  intro c p
  let J := matrixProductRadialEigenIdeal c
  let π := Ideal.Quotient.mkₐ k J
  have hblock (v : B) : matrixRadialEigenIdeal (c v) ≤
      Ideal.comap (rename (Prod.mk v) : Y →ₐ[k] YB).toRingHom J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span (Set.mem_range_self (f := fun b : B × Fin n =>
      rename (Prod.mk b.1) (q b.2 - C (c b.1 b.2))) (v, j))
  have hint_X (b : B × Fin n) : IsIntegral k (π (X b)) := by
    obtain ⟨a, ha, hp⟩ := matrixRadialCoordinate_annihilator (c b.1) b.2
    refine ⟨a, ha, ?_⟩
    have he := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr (hblock b.1 hp)
    change π (rename (Prod.mk b.1) (Polynomial.aeval (X b.2) a)) = 0 at he
    rw [← Polynomial.aeval_algHom_apply (rename (Prod.mk b.1) : Y →ₐ[k] YB),
      rename_X, ← Polynomial.aeval_algHom_apply π] at he
    exact he
  have h : IsIntegral k (π p) := by
    induction p using MvPolynomial.induction_on with
    | C d =>
      rw [← algebraMap_eq, AlgHom.commutes]
      exact isIntegral_algebraMap
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]
      exact h₁.add h₂
    | mul_X p₁ b hp =>
      rw [map_mul]
      exact hp.mul (hint_X b)
  obtain ⟨a, ha, h0⟩ := h
  refine ⟨a, ha, (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp ?_⟩
  change π (Polynomial.aeval p a) = 0
  rw [← Polynomial.aeval_algHom_apply π]
  exact h0

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Polynomial evaluation in a finite commuting family of block-coordinate operators. -/
def matrixProductRadialSpectralEvaluation [Fintype B]
    (D : B × Fin n → Module.End k V) (hD : ∀ i j, Commute (D i) (D j)) :
    YB →ₐ[k] Module.End k V :=
  let e := Fintype.equivFin (B × Fin n)
  (matrixRadialSpectralEvaluation (D ∘ e.symm) (fun i j => hD (e.symm i) (e.symm j))).comp
    (rename e)

@[simp] theorem matrixProductRadialSpectralEvaluation_X [Fintype B]
    (D : B × Fin n → Module.End k V) (hD : ∀ i j, Commute (D i) (D j)) (b : B × Fin n) :
    matrixProductRadialSpectralEvaluation D hD (X b) = D b := by
  simp [matrixProductRadialSpectralEvaluation]

theorem matrixProductRadialSpectralEvaluation_rename [Fintype B]
    (D : B × Fin n → Module.End k V) (hD : ∀ i j, Commute (D i) (D j)) (v : B)
    (p : Y) :
    matrixProductRadialSpectralEvaluation D hD (rename (Prod.mk v) p) =
      matrixRadialSpectralEvaluation (fun i => D (v, i))
        (fun i j => hD (v, i) (v, j)) p := by
  let f := (matrixProductRadialSpectralEvaluation D hD).comp (rename (Prod.mk v))
  let g := matrixRadialSpectralEvaluation (fun i => D (v, i)) (fun i j => hD (v, i) (v, j))
  have he : f = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, g]
  exact congrArg (fun m : Y →ₐ[k] Module.End k V => m p) he

/-- The joint eigenvalue equations make every element of their ideal annihilate the
common eigenvector in any operator realization of the polynomial algebra. -/
theorem matrixProductRadialEigenIdeal_annihilates
    (c : B → Fin n → k) (Ev : YB →ₐ[k] Module.End k V) (ψ : V)
    (hψ : ∀ v j, Ev (rename (Prod.mk v) (q j)) ψ = c v j • ψ)
    {p : YB} (hp : p ∈ matrixProductRadialEigenIdeal c) : Ev p ψ = 0 := by
  let I : Ideal YB :=
    { carrier := {p | Ev p ψ = 0}
      zero_mem' := by
        change Ev 0 ψ = 0
        rw [map_zero, LinearMap.zero_apply]
      add_mem' := fun {p p'} h h' => by
        change Ev p ψ = 0 at h
        change Ev p' ψ = 0 at h'
        change Ev (p + p') ψ = 0
        rw [map_add, LinearMap.add_apply, h, h', add_zero]
      smul_mem' := fun r p h => by
        change Ev p ψ = 0 at h
        change Ev (r * p) ψ = 0
        rw [map_mul, Module.End.mul_apply, h, map_zero] }
  have hle : matrixProductRadialEigenIdeal c ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨v, j⟩, rfl⟩
    change Ev (rename (Prod.mk v) (q j - C (c v j))) ψ = 0
    rw [map_sub, map_sub, LinearMap.sub_apply, hψ, rename_C,
      ← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, sub_self]
  exact hle hp

/-- Every polynomial in the joint coordinates acts on the common eigenvector
by an endomorphism with a monic annihilating polynomial at that vector. -/
theorem matrixProductRadialOperator_annihilator [CharZero k]
    (c : B → Fin n → k) (Ev : YB →ₐ[k] Module.End k V) (ψ : V)
    (hψ : ∀ v j, Ev (rename (Prod.mk v) (q j)) ψ = c v j • ψ)
    (p : YB) : ∃ a : Polynomial k, a.Monic ∧ Polynomial.aeval (Ev p) a ψ = 0 := by
  obtain ⟨a, ha, hp⟩ := matrixProductRadialAnnihilator c p
  exact ⟨a, ha, by
    rw [Polynomial.aeval_algHom_apply Ev]
    exact matrixProductRadialEigenIdeal_annihilates c Ev ψ hψ hp⟩

end Langlands.Archimedean
