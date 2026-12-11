import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Algebra.FiniteDimensionalLieQuotient
import Langlands.Representation.Archimedean.Kostant.ProductOppositeDualWeightProof
import Langlands.Representation.Archimedean.RightVermaCharacter
import Langlands.Representation.RealReductive.ComplexCoefficientDualCharacterStatement
import Langlands.Representation.RealReductive.ComplexGeneralLinearEnvelopingCenterProof

noncomputable section

open Langlands.Algebra Langlands.Algebra.LieEnvelopingEquiv
open Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Archimedean.ComplexGenericLarge (conjLieB conjLieB_apply)
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Module UniversalEnvelopingAlgebra
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

private def reversalUnits (n : ℕ) : (HarrisUnitaryLieAlgebra n Bool)ˣ where
  val := HarrisUnitaryLieAlgebra.mk fun _ => (VermaShifted.permUnit n Fin.revPerm).val
  inv := HarrisUnitaryLieAlgebra.mk fun _ => (VermaShifted.permUnit n Fin.revPerm).inv
  val_inv := funext fun _ => Units.mul_inv _
  inv_val := funext fun _ => (VermaShifted.permUnit n Fin.revPerm).inv_val

private theorem reversalConj_apply {n : ℕ} (X : HarrisUnitaryLieAlgebra n Bool)
    (b : Bool) (p q : Fin n) :
    (conjLieB (reversalUnits n) X).matrices b p q = X.matrices b p.rev q.rev := by
  rw [conjLieB_apply]
  change ((Equiv.Perm.permMatrix ℂ (Fin.revPerm (n := n))⁻¹) * X.matrices b *
    (Equiv.Perm.permMatrix ℂ Fin.revPerm) : Matrix (Fin n) (Fin n) ℂ) p q =
      X.matrices b p.rev q.rev
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.submatrix_apply, Equiv.Perm.inv_def, Fin.revPerm_symm]

/-- The two reversing permutation matrices put the opposite highest weight in
upper triangular order. The resulting action agrees on the enveloping center. -/
theorem complexCoefficientDualCharacter : ComplexCoefficientDualCharacterStatement.{w} := by
  classical
  intro n W _ _ _ ξ wt hirr hwt
  let c (b : Bool) (i : Fin n) := -(i.val : ℝ)
  have hc : ∀ b, StrictAnti (c b) := fun _ i j hij =>
    neg_lt_neg (Nat.cast_lt.mpr hij)
  obtain ⟨v, hv⟩ := hwt
  have hv' : IsProductHighestWeightVector ξ (fun b i => (wt b i : ℂ)) v := hv
  obtain ⟨f, -, hf⟩ := productOppositeDualWeight Bool (fun _ => n) W ξ hirr c
    (fun b => (hc b).injective) (fun b i => (wt b i : ℂ)) v (hv'.for_grading hc)
  let C := conjLieB (reversalUnits n)
  let δ := contragredientLie ξ
  let σ := δ.comp C
  have hC : ∀ (X : HarrisUnitaryLieAlgebra n Bool) b p q,
      (C X).matrices b p q = X.matrices b p.rev q.rev := reversalConj_apply
  have hsurj : Function.Surjective C := fun X => ⟨C X, by
    apply HarrisUnitaryLieAlgebra.ext
    funext b p q
    simp only [hC, Fin.rev_rev]⟩
  have hirrδ : IsIrreducibleLieRepresentation δ := isIrreducibleLieRepresentation_dual ξ hirr
  have : Nontrivial (Dual ℂ W) := hirrδ.1
  have hirrσ : IsIrreducibleLieRepresentation σ := by
    refine ⟨hirrδ.1, fun T hT => hirrδ.2 T (fun X x hx => ?_)⟩
    obtain ⟨Y, rfl⟩ := hsurj X
    exact hT Y x hx
  let wt' (b : Bool) (i : Fin n) := -wt b i.rev
  have hwσ : IsHarrisUnitaryHighestWeight σ wt' := by
    refine ⟨f, hf.1, ?_, ?_⟩
    · intro X hX
      apply hf.2.1 (C X)
      intro b p q hpq
      change (C X).matrices b p q = 0
      rw [hC]
      apply hX
      have hpq' : p ≤ q := by simpa [c] using hpq
      exact Fin.rev_le_rev.mpr hpq'
    · intro X hX
      have hDiag : ∀ b (p q : Fin n), p ≠ q → (C X).matrices b p q = 0 := by
        intro b p q hpq
        rw [hC]
        exact hX b p.rev q.rev (fun he => hpq (Fin.rev_injective he))
      have h := hf.2.2 (C X) hDiag
      change δ (C X) f = _ at h
      change δ (C X) f = _
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      calc
        (∑ p, -(wt b p : ℂ) * (C X).matrices b p p) =
            ∑ p, -(wt b p : ℂ) * X.matrices b p.rev p.rev := by simp only [hC]
        _ = ∑ p, (wt' b p : ℂ) * X.matrices b p p := by
          refine Fintype.sum_equiv Fin.revPerm _ _ fun p => ?_
          simp [wt', Fin.rev_rev]
  let e := (Module.finBasis ℂ (Dual ℂ W)).equivFun
  let T := e.conjAlgEquiv ℂ
  let η := T.toAlgHom.toLieHom.comp σ
  have hη (X : HarrisUnitaryLieAlgebra n Bool) (x : Dual ℂ W) :
      η X (e x) = e (σ X x) := by
    change (e.conjAlgEquiv ℂ (σ X)) (e x) = _
    simp [LinearEquiv.conjAlgEquiv_apply]
  have hirrη : IsIrreducibleLieRepresentation η := by
    refine ⟨e.injective.nontrivial, fun S hS => ?_⟩
    let Q := S.comap e.toLinearMap
    have hQ (X : HarrisUnitaryLieAlgebra n Bool) (x : Dual ℂ W) (hx : x ∈ Q) :
        σ X x ∈ Q := by
      change e (σ X x) ∈ S
      exact hη X x ▸ hS X (e x) hx
    rcases hirrσ.2 Q hQ with h | h
    · left
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      change x ∈ Q at hy
      rw [h, Submodule.mem_bot] at hy
      simp [hy]
    · right
      apply top_unique
      intro y _
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (h.symm ▸ Submodule.mem_top : x ∈ Q)
  have hwη : IsHarrisUnitaryHighestWeight η wt' := by
    obtain ⟨x, hx, hxUp, hxDiag⟩ := hwσ
    refine ⟨e x, fun he => hx (e.map_eq_zero_iff.mp he), ?_, ?_⟩
    · intro X hX
      rw [hη, hxUp X hX, map_zero]
    · intro X hX
      rw [hη, hxDiag X hX, map_smul]
  refine ⟨_, inferInstance, inferInstance, η, inferInstance, hirrη, hwη, fun z => ?_⟩
  have hLiftη : lift ℂ η = T.toAlgHom.comp (lift ℂ σ) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change lift ℂ η (ι ℂ X) = T (lift ℂ σ (ι ℂ X))
    rw [lift_ι_apply, lift_ι_apply]
    rfl
  have hLiftσ : lift ℂ σ = (lift ℂ δ).comp (Langlands.Algebra.LieEnvelopingEquiv.map C) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change lift ℂ σ (ι ℂ X) = lift ℂ δ (Langlands.Algebra.LieEnvelopingEquiv.map C (ι ℂ X))
    rw [map_generator, lift_ι_apply, lift_ι_apply]
    rfl
  have hFix : Langlands.Algebra.LieEnvelopingEquiv.map C z = z.val :=
    matrixFactors_envelopingCenter_fixed (reversalUnits n) z.property
  have hEqual : lift ℂ σ z = lift ℂ δ z := by
    rw [hLiftσ, AlgHom.comp_apply, hFix]
  refine ⟨lieCentralCharacter δ hirrδ z, ?_, lift_eq_lieCentralCharacter_smul δ hirrδ z⟩
  rw [hLiftη, AlgHom.comp_apply, hEqual, lift_eq_lieCentralCharacter_smul δ hirrδ, map_smul, map_one]

end Langlands.RealReductive
