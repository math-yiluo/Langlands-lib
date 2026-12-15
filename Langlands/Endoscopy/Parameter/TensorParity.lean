import Langlands.Endoscopy.Parameter.Tensor
import Langlands.Endoscopy.Parameter.ParityComparisonStatement
import Langlands.Endoscopy.Parameter.WeilParity

/-! # Parity of tensor products with a conjugate parameter -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind Langlands.LocalFactor CommonClosure

universe u
variable {m n : ℕ}

theorem tensorMatrix_transpose (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (tensorMatrix X Y)ᵀ = tensorMatrix Xᵀ Yᵀ := rfl

theorem tensorMatrix_smul (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (a b : ℂ) : tensorMatrix (a • X) (b • Y) = (a * b) • tensorMatrix X Y := by
  unfold tensorMatrix
  rw [smul_kronecker, kronecker_smul, map_smul, map_smul, smul_smul]

variable {Γ : Type u} [Group Γ] {D : ConjugationData Γ} {ρ : Γ →* ComplexGL m}
  {σ : Γ →* ComplexGL n} {a b : ℂ}

/-- Kronecker multiplication sends the two matrix parity signs to their product. -/
theorem HasMatrixParity.tensor (hρ : HasMatrixParity D ρ a) (hσ : HasMatrixParity D σ b) :
    HasMatrixParity D (tensorGL.comp (ρ.prod σ)) (a*b) := by
  obtain ⟨ha, X, hi, hp⟩ := hρ
  obtain ⟨hb, Y, hj, hq⟩ := hσ
  refine ⟨?_, tensorGL (X,Y), ?_, ?_⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  · intro g
    change (tensorMatrix (ρ (D.c g)).val (σ (D.c g)).val)ᵀ * tensorMatrix X.val Y.val *
      tensorMatrix (ρ g).val (σ g).val = tensorMatrix X.val Y.val
    rw [tensorMatrix_transpose, ← tensorMatrix_mul, ← tensorMatrix_mul, hi, hj]
  · change (tensorMatrix X.val Y.val)ᵀ = (a*b) • (tensorMatrix X.val Y.val *
      tensorMatrix (ρ D.d).val (σ D.d).val)
    rw [tensorMatrix_transpose, hp, hq, tensorMatrix_smul, tensorMatrix_mul]

theorem HasParity.tensor (hρ : HasParity D ρ a) (hσ : HasParity D σ b)
    (hM : ParityMatrixStatement.{u}) : HasParity D (tensorGL.comp (ρ.prod σ)) (a*b) :=
  (hM _ _ _ _ _).mpr (((hM _ _ _ _ _).mp hρ).tensor ((hM _ _ _ _ _).mp hσ))

namespace QuadraticWeilLift
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : QuadraticWeilLift F E) (A : ARep nonarchimedean (weilSubgroup F E) m)
  (B : ARep nonarchimedean (weilSubgroup F E) n)

/-- Precompose in the Weil coordinate by the action of the chosen lift. -/
def conjugateA : ARep nonarchimedean (weilSubgroup F E) m := by
  refine ⟨A.val.comp s.aData.c.toMonoidHom, ⟨fun w => A.property.1.1 (s.action w),
    A.property.1.2.1.comp s.continuous_action, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨q,hq⟩ := A.property.1.2.2 i j
    refine ⟨q, fun d a => ?_⟩
    change (A.val ((s.action 1,d),a)).val i j = _
    rw [map_one]
    exact hq d a
  · change IsCompact (closure (Set.range (aWeil A.val ∘ s.action)))
    rw [Set.range_comp, s.action.surjective.range_eq, Set.image_univ]
    exact A.property.2

theorem conjugateA_hasParity (h : HasParity s.aData A.val a) :
    HasParity s.aData (s.conjugateA A).val a := by
  obtain ⟨ha,X,⟨hX,hi⟩,hp⟩ := h
  refine ⟨ha,X,⟨hX,fun g => hi (s.aData.c g)⟩,?_⟩
  intro x y
  change X x y = a * X y ((A.val (s.aData.c s.aData.d)).val *ᵥ x)
  rw [s.aData.fixed, ← hp]

theorem diagonalA_hasParity (h : HasParity s.aData A.val a) :
    HasParity s.aData (diagonalA A).val a := by
  obtain ⟨ha,X,⟨hX,hi⟩,hp⟩ := h
  refine ⟨ha,X,⟨hX,?_⟩,hp⟩
  rintro ⟨⟨w,d⟩,r⟩ x y
  exact hi ((w,r),r) x y

/-- Input to the pairwise factors in Proposition 4.5.2. -/
def conjugateTensor : ARep nonarchimedean (weilSubgroup F E) (m*n) :=
  tensorA A (s.conjugateA B)

theorem conjugateTensor_hasParity (hA : HasParity s.aData A.val a) (hB : HasParity s.aData B.val b)
    (hM : ParityMatrixStatement.{u}) : HasParity s.aData (s.conjugateTensor A B).val (a*b) :=
  hA.tensor (s.conjugateA_hasParity B hB) hM

theorem conjugateTensor_swap : s.conjugateTensor (swapRep A) (swapRep B) =
    swapRep (s.conjugateTensor A B) := rfl

theorem conjugateTensor_diagonalA : s.conjugateTensor (diagonalA A) (diagonalA B) =
    diagonalA (s.conjugateTensor A B) := rfl

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
