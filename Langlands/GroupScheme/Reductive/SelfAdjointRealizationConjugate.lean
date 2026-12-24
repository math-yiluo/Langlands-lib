import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof

/-! # Adjoint-stable conjugation for a prescribed representation -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix ComplexOrder

namespace Langlands.GroupScheme.SelfAdjointRealization

open Langlands.Group Langlands.Group.FormSelfAdjointMean
open Langlands.Group.AlgebraicMatrixPowers (IsPolynomiallyDefined)
open Langlands.GroupScheme.GeneralLinear (values)

variable {n : Type} [Fintype n] [DecidableEq n]

section Transfer

/-- Algebraic closure transfers through a ring equivalence between fields in different
universes. -/
private theorem algClosedTransfer {A : Type} [Field A] [IsAlgClosed A]
    (B : Type u) [Field B] (e : A ≃+* B) : IsAlgClosed B := by
  apply IsAlgClosed.of_exists_root
  intro p hmp hp
  have hpe : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (k := A) (p.map e.symm.toRingHom) hpe
  refine ⟨e x, ?_⟩
  rw [Polynomial.IsRoot] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hx hpe hp hmp
  induction p using Polynomial.induction_on <;> simp_all

/-- The complex numbers in the universe `u`, with their norm transported along `ULift`. -/
@[instance_reducible]
private def complexLiftRCLike : RCLike (ULift.{u} ℂ) := by
  let : NormedField (ULift.{u} ℂ) :=
    NormedField.induced _ _ ULift.ringEquiv ULift.down_injective
  exact Analytic.rclikeOfNormPreservingRingEquiv ULift.ringEquiv (fun _ => rfl)

/-- A field with `I = 0` embeds into the lifted complex numbers through its real part. -/
@[instance_reducible]
private def complexLiftAlgebra {k : Type u} [RCLike k] (hI : (RCLike.I : k) = 0) :
    Algebra k (ULift.{u} ℂ) :=
  ((ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.toRingHom.comp
    (Complex.ofRealHom.comp (RCLike.realRingEquiv hI).toRingHom)).toAlgebra

private theorem complexLiftAlgebra_scalarTower {k : Type u} [RCLike k] (hI : (RCLike.I : k) = 0) :
    letI := complexLiftRCLike.{u}
    letI := complexLiftAlgebra hI
    IsScalarTower ℝ k (ULift.{u} ℂ) := by
  let := complexLiftRCLike.{u}
  let := complexLiftAlgebra hI
  apply IsScalarTower.of_algebraMap_eq
  intro r
  apply ULift.down_injective
  change (r : ℂ) = (RCLike.re (algebraMap ℝ k r) : ℂ)
  rw [RCLike.ofReal_re]

end Transfer

/-- A prescribed closed representation admits an adjoint-stable conjugate over the ground
field. The conjugating matrix relates their values on all rational points. -/
theorem exists_starStable_conjugate {k : Type u} [RCLike k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (ρ : MatrixRepresentation G n) (hρ : IsClosedSubgroup ρ) :
    ∃ (σ : MatrixRepresentation G n) (p : GL n k), IsClosedSubgroup σ ∧
      (∀ g ∈ (σ.affineMatrix (CommAlgCat.of k k)).range,
        star g ∈ (σ.affineMatrix (CommAlgCat.of k k)).range) ∧
      ∀ x, σ.affineMatrix (CommAlgCat.of k k) x =
        p * ρ.affineMatrix (CommAlgCat.of k k) x * p⁻¹ := by
  suffices h : ∃ J : GL n k, J.val.PosDef ∧
      ∀ g ∈ (ρ.affineMatrix (CommAlgCat.of k k)).range,
        J⁻¹ * star g * J ∈ (ρ.affineMatrix (CommAlgCat.of k k)).range by
    obtain ⟨J, hJ, hform⟩ := h
    refine ⟨ρ.positiveFormConjugate J hJ, PositiveFormNormalization.normalizingMatrix J hJ,
      ρ.isClosedSubgroup_positiveFormConjugate J hJ hρ,
      ρ.star_mem_positiveFormConjugate_range J hJ hform, ?_⟩
    intro x
    rw [MatrixRepresentation.positiveFormConjugate_affineMatrix,
      PositiveFormNormalization.normalizedHom_apply]
  by_cases hI : (RCLike.I : k) = 0
  · let := complexLiftRCLike.{u}
    let := complexLiftAlgebra hI
    have := complexLiftAlgebra_scalarTower hI
    have : IsAlgClosed (ULift.{u} ℂ) := algClosedTransfer _ ULift.ringEquiv.symm
    exact exists_posDef_form_of_real (S := ULift.{u} ℂ)
      (fun z => RCLike.conj_eq_iff_im.mpr (RCLike.im_eq_zero hI z)) hG ρ hρ
  · have : IsAlgClosed k := algClosedTransfer k
      (RCLike.complexRingEquiv ((RCLike.I_eq_zero_or_im_I_eq_one (K := k)).resolve_left hI)).symm
    exact exists_posDef_form hG ρ hρ

end Langlands.GroupScheme.SelfAdjointRealization
