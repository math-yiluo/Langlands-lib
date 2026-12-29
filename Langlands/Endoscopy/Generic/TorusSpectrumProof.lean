import Langlands.Endoscopy.Generic.TorusSpectrum
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Rational.IndependentWeightProductProof
import Langlands.GroupScheme.SubgroupBaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Spectral detection using weight projections -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Polynomial
open scoped _root_.CategoryTheory.MonObj Matrix
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace TorusSpectrum
variable (R : Type v) [CommRing R] {K : Type u} [Field K] [IsAlgClosed K] [Algebra R K]

private theorem projectors {I : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (s : Finset I) (P : I → Matrix (Fin n) (Fin n) K) (c : I → K)
    (hs : ∑ i ∈ s, P i = 1) (he : ∀ i, P i ≠ 0 → A * P i = c i • P i)
    (he' : ∀ i, P i ≠ 0 → P i * A = c i • P i) :
    (∀ j, IsIntegral R (A.charpoly.coeff j)) ↔ ∀ i, P i ≠ 0 → IsIntegral R (c i) := by
  constructor
  · intro hc i hi
    have hcol : ∃ b, (fun a => P i a b) ≠ 0 := by
      by_contra! h
      exact hi (Matrix.ext fun a b => congrFun (h b) a)
    obtain ⟨b,hb⟩ := hcol
    let v := fun a => P i a b
    have hAv : A *ᵥ v = c i • v := by
      funext a
      exact congrFun (congrFun (he i hi) a) b
    have hr : A.charpoly.eval (c i) = 0 := by
      rw [Matrix.eval_charpoly]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨v,hb,?_⟩
      rw [Matrix.sub_mulVec, hAv, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    have hd := Polynomial.natDegree_pos_of_eval₂_root (Matrix.charpoly_monic A).ne_zero
      (RingHom.id K) (z := c i) hr (fun _ h => h)
    exact IsIntegral.of_aeval_monic_of_isIntegral_coeff (Matrix.charpoly_monic A) hd.ne'
      (by rw [hr]; exact isIntegral_zero) hc
  · intro hint j
    apply Polynomial.isIntegral_coeff_of_factors A.charpoly
      (by rw [(Matrix.charpoly_monic A).leadingCoeff]; exact isIntegral_one) (IsAlgClosed.splits _)
      _ j
    intro x hx
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hx
    obtain ⟨v,hv,heig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
    rw [Matrix.sub_mulVec, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at heig
    have hex : ∃ i ∈ s, P i *ᵥ v ≠ 0 := by
      by_contra! h
      apply hv
      calc
        v = (∑ i ∈ s, P i) *ᵥ v := by rw [hs, Matrix.one_mulVec]
        _ = 0 := by rw [Matrix.sum_mulVec]; exact Finset.sum_eq_zero h
    obtain ⟨i,_,hi⟩ := hex
    have hP : P i ≠ 0 := fun h => hi (by rw [h, Matrix.zero_mulVec])
    have eq : x • (P i *ᵥ v) = c i • (P i *ᵥ v) := by
      rw [← Matrix.mulVec_smul, heig, Matrix.mulVec_mulVec, he' i hP, Matrix.smul_mulVec]
    rw [(smul_left_injective K hi) eq]
    exact hint i hP

private def values (T : CommGroupScheme (Spec (CommRingCat.of K))) (t : lieKernel T.toGrp K)
    (c : K) : characterLattice T →+ K :=
  AddMonoidHom.mk' (fun χ => c * (Lie.characterValue χ t.val : DualNumber K).snd) (by
    have hf (χ : characterLattice T) : (Lie.characterValue χ t.val : DualNumber K).fst = 1 := by
      have h := CocharacterDatum.characterValue_affineMap χ (TrivSqZeroExt.fstHom K K K) t.val
      have ht : Lie.affineMap T.toGrp (TrivSqZeroExt.fstHom K K K) t.val = 1 := t.property
      rw [ht, CocharacterDatum.characterValue_one] at h
      exact (congrArg Units.val h).symm
    intro χ ψ
    rw [IndependentWeightProduct.characterValue_add, Units.val_mul, TrivSqZeroExt.snd_mul,
      hf, hf, one_smul, MulOpposite.op_one, one_smul, mul_add, add_comm])

end TorusSpectrum

open TorusSpectrum CharacterRestrictionFiniteIndex

theorem torusSpectrum : TorusSpectrumStatement.{u,v} := by
  classical
  intro R _ K _ _ _ T n σ hT hσ t c
  obtain ⟨I,hI,⟨φ⟩⟩ := hT
  let _ : Fintype I := Fintype.ofFinite I
  let P := weight σ I φ.inv
  let s := weightSupport σ I φ.inv
  let δ := (values T t c).comp (characterExponents φ).symm.toAddMonoidHom
  let A := c • σ.tangentMatrix K t
  have decomp : A = ∑ i ∈ s, δ i • P i := by
    have ht : Lie.targetMap φ.inv K (Lie.targetMap φ.hom K t) = t := by
      apply Subtype.ext
      change (t.val ≫ φ.hom.hom.hom) ≫ φ.inv.hom.hom = t.val
      rw [Category.assoc]
      change t.val ≫ (φ.hom ≫ φ.inv).hom.hom = t.val
      rw [φ.hom_inv_id]
      exact Category.comp_id t.val
    unfold A
    conv_lhs => rw [← ht, Lie.tangentMatrix_splitTorus_weight_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change _ = (c * (Lie.characterValue ((characterExponents φ).symm i) t.val :
      DualNumber K).snd) • P i
    rw [RelativeRoot.characterValue_eq_exponentValue φ, AddEquiv.apply_symm_apply, mul_smul]
    rfl
  have hmem (i) (hi : P i ≠ 0) : i ∈ s := by
    by_contra h
    exact hi (weight_eq_zero σ I φ.inv h)
  have left (i) (hi : P i ≠ 0) : A * P i = δ i • P i := by
    rw [decomp, Finset.sum_mul]
    simp only [smul_mul_assoc, P, weight_mul_weight, smul_ite, smul_zero,
      Finset.sum_ite_eq', hmem i hi, ↓reduceIte]
  have right (i) (hi : P i ≠ 0) : P i * A = δ i • P i := by
    rw [decomp, Finset.mul_sum]
    simp only [mul_smul_comm, P, weight_mul_weight, smul_ite, smul_zero,
      Finset.sum_ite_eq, hmem i hi, ↓reduceIte]
  refine (projectors R A s P δ (sum_weight σ I φ.inv) left right).trans ?_
  constructor
  · intro h χ
    have hm : Mono (φ.inv.hom.hom ≫ σ.hom.hom).left := by
      have : IsClosedImmersion (φ.inv ≫ σ).hom.hom.left :=
        (IsClosedSubgroup.of_iso φ.symm).comp hσ
      exact (inferInstance : Mono (φ.inv ≫ σ).hom.hom.left)
    have hle : AddSubgroup.closure {i | P i ≠ 0} ≤
        (integralClosure R K).toSubring.toAddSubgroup.comap δ :=
      (AddSubgroup.closure_le _).mpr fun i hi => h i hi
    rw [show AddSubgroup.closure {i | P i ≠ 0} = ⊤ from closure_weights_eq_top σ I φ.inv hm] at hle
    have hχ : IsIntegral R (δ (characterExponents φ χ)) :=
      hle (AddSubgroup.mem_top _)
    change IsIntegral R (values T t c ((characterExponents φ).symm (characterExponents φ χ))) at hχ
    rw [AddEquiv.symm_apply_apply] at hχ
    exact hχ
  · exact fun h i _ => h ((characterExponents φ).symm i)

end Langlands.Endoscopy.Generic
