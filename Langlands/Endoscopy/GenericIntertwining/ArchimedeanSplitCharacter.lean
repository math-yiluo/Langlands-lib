import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockRanks
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAdjointSigns
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminantProof

/-! # Character of a single absolute adjoint line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned LiftScalar ClassicalAdjoint CentralBlocks
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open scoped Classical Pointwise

variable {k : Kind} {n : ℕ} {L : Levi k n} {P : Path (Weight n)}
  {α : Lattice n} {β : Weight n}

namespace ClassicalAdjoint

/-- Reverse all signs twice so every positive weight enters the Levi determinant formula. -/
private def doubleReversal (P : Path (Weight n)) : Path (Weight n) where
  P₁ := P.P₁
  P₂ := -P.P₁
  P₃ := P.P₁
  disj₁ := P.disj₁
  disj₂ := by rw [neg_neg]; exact P.disj₁.symm
  disj₃ := P.disj₁
  w₁ := AddMonoidHom.id _
  w₂ := AddMonoidHom.id _
  maps₁ _ h := by rw [neg_neg, Finset.union_comm]; exact h
  maps₂ _ h := by rw [neg_neg, Finset.union_comm] at h; exact h

theorem lines_eq_single (h : L.splitCenter = ⊤) (hα : α ∈ positive k n) :
    lines L (restrict L α) = {α} := by
  ext x
  rw [lines, Finset.mem_filter, Finset.mem_singleton, (restrict_injective h).eq_iff]
  exact ⟨And.right, fun e => ⟨e.symm ▸ hα, e⟩⟩

theorem coord_full (h : L.splitCenter = ⊤) (i : Fin n) : coord L i ≠ 0 := by
  intro he
  have hi := congrFun he ⟨axis i, by rw [h]; trivial⟩
  simp [coord, axis] at hi

theorem block_full (h : L.splitCenter = ⊤) (i : Fin n) : block L i = axis i := by
  funext j
  have hne : coord L j ≠ -coord L i := by
    intro he
    have hi := congrFun he ⟨axis i, by rw [h]; trivial⟩
    by_cases hj : j = i <;> simp [coord, axis, hj] at hi
  have he : coord L j = coord L i ↔ j = i := by
    refine ⟨fun e => ?_, by rintro rfl; rfl⟩
    by_contra hj
    have hi := congrFun e ⟨axis i, by rw [h]; trivial⟩
    simp [coord, axis, hj] at hi
  simp [block, hne, he, axis, Pi.single_apply]

variable {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}
  (hη : η ^ 2 = 1) (ht : Twist.split.Fits L) (φ : Parameter L .split η)

/-- The character evaluated as a product of powers of the coordinate block determinants. -/
def Parameter.rootValue (φ : Parameter L .split η) (α : Lattice n) (w : W) : ℂ :=
  ∏ i, (φ.blockMatrix i w).det ^ α i

private theorem split_pin (w : W) (β : Weight n) :
    ((adjointDiagram hη ht φ).pin β).representation w = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply (adjointPair_adjoint hη ht φ).injective
  change adjointRead hη ht φ ((adjointDiagram hη ht φ).ρ w x.val) = adjointRead hη ht φ x.val
  rw [adjointDiagram_apply]
  simp [twistLie]

include hη ht in
theorem Parameter.determinant_root (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L)
    (h : L.splitCenter = ⊤) (hα : α ∈ positive k n) (hβ : restrict L α ∈ P.P₁) (w : W) :
    ((constituent hη ht φ (restrict L α)).toFiniteRepresentation.determinantCharacter w : ℂ) =
      φ.rootValue α w := by
  let J := φ.toClassical hL ht hη (doubleReversal P) h₁ w
  have hr : restrict L α ∈ (doubleReversal P).returning := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hβ, hβ, by
      change -(restrict L α) ∈ -P.P₁
      simpa using hβ, hβ⟩
  have hd := leviDeterminant _ _ _ _ (J.levi _ hr)
  have hi : (J.pinned (restrict L α)).val.representation w = 1 := split_pin hη ht φ w _
  rw [hi, map_one, mul_one, lines_eq_single h hα, Finset.sum_singleton] at hd
  refine hd.trans ?_
  let d := diagUnit (φ.triangularizer w).property.2.2
  change ((torusOf d α).toMul : ℂ) = _
  rw [torusOf_toMul]
  apply Finset.prod_congr rfl
  intro i _
  have hi' := φ.toClassical_blockDet hL ht hη (doubleReversal P) h₁ w (by decide) i (coord_full h i)
  change ((torusOf d (block L i)).toMul : ℂ) = _ at hi'
  rw [block_full h, torusOf_axis] at hi'
  exact congrArg (fun z : ℂ => z ^ α i) hi'

end ClassicalAdjoint

namespace ArchimedeanClassical.RelativeGrading

open ArchimedeanFactors FiniteRepresentation

private theorem det_singleton {W : Type} [Group W] [TopologicalSpace W]
    (χ : W →* ℂˣ) (w : W) :
    ((sum (FiniteRepresentation.of (characterRepresentation χ))
      (zeroRepresentation W).val).determinantCharacter w : ℂ) = χ w := by
  rw [determinantCharacter_apply]
  change LinearMap.det (LinearMap.prodMap ((χ w : ℂ) • LinearMap.id (R := ℂ) (M := ℂ))
    (LinearMap.id (R := ℂ) (M := Fin 0 → ℂ))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
    Module.finrank_self, pow_one, mul_one, mul_one]

variable (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L) (ht : Twist.split.Fits L)
  (h : L.splitCenter = ⊤) (hα : α ∈ positive k n) (hβ : restrict L α ∈ P.P₁)

include h hα hβ in
theorem complex_character (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
    (hφ : φ.Bounded) {χ : ComplexCharacterData} {hχ : χ.exponent.re = 0}
    (hc : complexModelAt hL h₁ ht φ hφ (restrict L α) = ComplexBlocks.singleCharacter χ hχ)
    (w : ComplexWeil) : (χ.character w : ℂ) = φ.rootValue α w := by
  let J := φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
  let H := φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)
  let A := J.complexPresentationsOfCompact H (restrict L α)
  have he : A.blocks = [χ] := congrArg ComplexBlocks.blocks hc
  refine Eq.trans ?_ (φ.determinant_root (one_pow 2) ht hL h₁ h hα hβ w)
  change _ = ((J.V (restrict L α)).val.determinantCharacter w : ℂ)
  rw [← determinantCharacter_eq A.intertwiner, he]
  exact (det_singleton χ.character.toMonoidHom w).symm

include h hα hβ in
theorem real_character (φ : ClassicalAdjoint.Parameter L .split component)
    (hφ : φ.Bounded) {χ : RealCharacterData} {hχ : χ.exponent.re = 0}
    (hc : realModelAt hL h₁ ht φ hφ (restrict L α) = RealBlocks.singleCharacter χ hχ)
    (w : RealWeil) : (χ.character (RealWeil.abelianCoordinate w) : ℂ) = φ.rootValue α w := by
  let J := φ.toClassical hL ht component_square P h₁ RealWeil.j
  let H := φ.toClassical_compact component_square ht hL hφ P h₁ RealWeil.j
  let A := J.realPresentationsOfCompact H (restrict L α)
  have he : A.blocks = [.character χ] := congrArg RealBlocks.blocks hc
  refine Eq.trans ?_ (φ.determinant_root component_square ht hL h₁ h hα hβ w)
  change _ = ((J.V (restrict L α)).val.determinantCharacter w : ℂ)
  rw [← determinantCharacter_eq A.intertwiner, he]
  exact (det_singleton (χ.character.comp RealWeil.abelianCoordinate).toMonoidHom w).symm

end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
