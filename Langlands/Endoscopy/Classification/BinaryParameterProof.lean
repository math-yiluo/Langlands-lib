import Langlands.Endoscopy.Classification.BinaryParameter
import Langlands.Endoscopy.Classification.BlockStringsProof
import Langlands.Endoscopy.Parameter.ParityMatrix
import Langlands.Endoscopy.Parameter.ParameterConjugationProof
import Langlands.LinearAlgebra.GramQuadraticComparison
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Simultaneous diagonalization and descent for split binary parameters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind
open _root_.Matrix Langlands.LinearAlgebra.OrthogonalCocycleDescent

universe u
namespace BinaryWeight

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def J : Mat := !![0,1;1,0]

private theorem hyperbolic (A : ComplexGL 2) (hs : A.valᵀ = A.val) :
    ∃ C : ComplexGL 2, C.valᵀ * J * C.val = A.val := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have sep {B : Mat} (hb : Bᵀ = B) (hu : IsUnit B) :
      (QuadraticMap.associated B.toQuadraticForm').SeparatingLeft := by
    change (QuadraticMap.associatedHom ℂ (LinearMap.BilinMap.toQuadraticMap
      (Matrix.toLinearMap₂' ℂ (S₁ := ℂ) (S₂ := ℂ) B))).SeparatingLeft
    rw [QuadraticMap.associated_left_inverse ℂ (bilinear_symm_of_matrix_symm hb)]
    exact (LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero).1
  have hj : Jᵀ = J := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hu : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [J]
  obtain ⟨P, h⟩ := gramCongruent_of_equivalent hs hj
    (QuadraticForm.equivalent_of_isAlgClosed _ _ (sep hs A.isUnit) (sep hj hu))
  refine ⟨((Matrix.isUnit_transpose _).mpr P.isUnit).unit, ?_⟩
  change P.valᵀᵀ * J * P.valᵀ = A.val
  rw [transpose_transpose]
  exact h

private theorem entries (M : Mat) (hi : Mᵀ * J * M = J) (hd : M.det = 1) :
    M 0 0 * M 1 1 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 := by
  have h (i j : Fin 2) := congrArg (fun B : Mat => B i j) hi
  have h₀ := h 0 0
  have h₁ := h 1 1
  have h₂ := h 0 1
  simp [J, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
  rw [Matrix.det_fin_two] at hd
  have he : M 0 0 * M 1 1 = 1 := by linear_combination (hd + h₂) / 2
  have hn : M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 := mul_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  refine ⟨he, (mul_eq_zero.mp (show M 0 1 * M 1 1 = 0 by linear_combination h₁ / 2)).resolve_right hn.2,
    (mul_eq_zero.mp (show M 0 0 * M 1 0 = 0 by linear_combination h₀ / 2)).resolve_left hn.1⟩

private theorem diagonalize {Γ : Type u} [Group Γ] (ρ : Γ →* ComplexGL 2)
    (h : ForEvenO 1 1 ρ) : ∃ (C : ComplexGL 2) (μ : Γ →* ℂˣ),
      ∀ x, (C * ρ x * C⁻¹).val = !![(μ x : ℂ),0;0,(μ x : ℂ)⁻¹] := by
  obtain ⟨hp, hd⟩ := h
  rw [parityMatrix Γ (.untwisted Γ) _ ρ 1] at hp
  obtain ⟨_, A, hi, hs⟩ := hp
  simp only [ConjugationData.untwisted, MulAut.one_apply, map_one, Units.val_one,
    Matrix.mul_one, one_smul] at hi hs
  obtain ⟨C,hC⟩ := hyperbolic A hs
  let σ : Γ →* ComplexGL 2 := (MulAut.conj C).toMonoidHom.comp ρ
  have he (x : Γ) : (σ x).val 0 0 * (σ x).val 1 1 = 1 ∧
      (σ x).val 0 1 = 0 ∧ (σ x).val 1 0 = 0 := by
    apply entries
    · have hx : (σ x).val * C.val = C.val * (ρ x).val := by
        change (C * ρ x * C⁻¹).val * C.val = _
        rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
      apply ((Matrix.isUnit_transpose _).mpr C.isUnit).mul_left_cancel
      apply C.isUnit.mul_right_cancel
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.mul_assoc _ (σ x).val, hx, Matrix.transpose_mul]
      simpa only [← hC, Matrix.mul_assoc] using hi x
    · have hd' : GeneralLinearGroup.det (ρ x) = 1 := DFunLike.congr_fun hd x
      have det : GeneralLinearGroup.det (C * ρ x * C⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, hd', mul_one, mul_inv_cancel]
      exact congrArg Units.val det
  let μ : Γ →* ℂˣ := {
    toFun := fun x => ⟨(σ x).val 0 0, (σ x).val 1 1, (he x).1, (mul_comm _ _).trans (he x).1⟩
    map_one' := by apply Units.ext; simp
    map_mul' := by
      intro x y
      apply Units.ext
      change (σ (x*y)).val 0 0 = (σ x).val 0 0 * (σ y).val 0 0
      simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (he x).2.1] }
  refine ⟨C, μ, fun x => ?_⟩
  change (σ x).val = _
  rw [← Units.val_inv_eq_inv_val]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (he x).2.1
  · exact (he x).2.2
  · rfl

private theorem trivial (μ : SL₂ →* ℂˣ) (a : SL₂) : μ a = 1 := by
  apply MonoidHom.mem_ker.mp
  apply Abelianization.commutator_subset_ker
  rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)]
  exact Subgroup.mem_top _

private theorem onWeil {W : Type u} [Group W]
    (μ : ASource nonarchimedean W →* ℂˣ) (w : W) (d a : SL₂) :
    μ ((w,d),a) = μ ((w,1),1) := by
  let ι := MonoidHom.inl (W × SL₂) SL₂
  have hd : μ ((1,d),1) = 1 := trivial (μ.comp (ι.comp (MonoidHom.inr W SL₂))) d
  have ha : μ (1,a) = 1 := trivial (μ.comp (MonoidHom.inr (W × SL₂) SL₂)) a
  have he : (((w,d),a) : (W × SL₂) × SL₂) = ((w,1),1) * ((1,d),1) * (1,a) := by
    simp
  rw [he, map_mul, map_mul, hd, ha, mul_one, mul_one]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {e : ReciprocityCandidate F} {ψ : (binaryIndex F).Param} {χ : QuasiCharacter F}

theorem exists_weight (e : ReciprocityCandidate F) (ψ : (binaryIndex F).Param) :
    ∃ χ, BinaryWeight F e ψ χ := by
  obtain ⟨A,hA,hfit⟩ : ∃ A : ARep nonarchimedean (localWeilGroup F) 2,
      aClassOf A = ψ.val ∧ ForEvenO 1 1 A.val := ψ.property
  obtain ⟨C,μ,hμ⟩ := diagonalize A.val hfit
  let W := localWeilGroup F
  let σ : AHom nonarchimedean W 2 := (MulAut.conj C).toMonoidHom.comp A.val
  have hc (x) : C * A.val x = σ x * C := (inv_mul_cancel_right _ _).symm
  have hs : IsA σ :=
    ((parameterConjugation nonarchimedean W 2).2 A.val σ C hc).2.2.2.2.2.mp A.property
  let B : ARep nonarchimedean W 2 := ⟨σ,hs⟩
  have hb : aClassOf A = aClassOf B := Quotient.sound ⟨C,hc⟩
  let ν := μ.comp ((MonoidHom.inl (W × SL₂) SL₂).comp (MonoidHom.inl W SL₂))
  have hv : Continuous (fun w => (ν w : ℂ)) := by
    have he : (fun w => (ν w : ℂ)) = (fun w => (aWeil σ w).val 0 0) := by
      funext w
      change (μ ((w,1),1) : ℂ) = (C * A.val ((w,1),1) * C⁻¹).val 0 0
      rw [hμ]
      rfl
    rw [he]
    exact (Units.continuous_val.comp hs.1.2.1).matrix_elem _ _
  have hv' : Continuous (fun w => ((ν w)⁻¹ : ℂˣ).val) := by
    have hfun : (fun w => ((ν w)⁻¹ : ℂˣ).val) = (fun w => (ν w : ℂ))⁻¹ := by
      funext w
      exact Units.val_inv_eq_inv_val (ν w)
    rw [hfun]
    exact hv.inv₀ (fun w => (ν w).ne_zero)
  let τ : W →ₜ* ℂˣ := { toMonoidHom := ν, continuous_toFun :=
    Units.continuous_iff.mpr ⟨hv, hv'⟩ }
  let χ := LocalFactor.RankOne.fieldCharacter F e τ
  have he (w : W) : χ (reciprocityHom F e w) = μ ((w,1),1) :=
    DFunLike.congr_fun (LocalFactor.RankOne.weilCharacter_fieldCharacter F e τ) w
  refine ⟨χ,B,hb.symm.trans hA,fun w d a => ?_⟩
  rw [he, ← onWeil μ w d a]
  exact hμ _

theorem both (h : BinaryWeight F e ψ χ) :
    (binaryIndex F).Tempered ψ ∧ (binaryIndex F).CoTempered ψ := by
  obtain ⟨A,hA,hd⟩ := h
  have ht : (binaryIndex F).Tempered ψ := by
    refine ⟨A,hA,fun a => ?_⟩
    apply Units.ext
    change (A.val ((1,1),a)).val = _
    rw [hd, ← hd 1 1 1]
    exact congrArg Units.val A.val.map_one
  refine ⟨ht, ψ, ht, ?_⟩
  rw [← hA]
  change aClassOf (swapRep A) = aClassOf A
  apply congrArg (aClassOf (N := 2))
  apply Subtype.ext
  ext ⟨⟨w,d⟩,a⟩ : 1
  apply Units.ext
  exact (hd w a d).trans (hd w d a).symm

theorem norm_one (h : BinaryWeight F e ψ χ) (t) : ‖(χ t : ℂ)‖ = 1 := by
  let _ := F.canonicalTopologicalData.topology
  obtain ⟨A,_,hd⟩ := h
  apply norm_one_of_bounded_character χ.toMonoidHom
  have hc : Continuous (fun M : ComplexGL 2 => ‖M.val 0 0‖) :=
    (Units.continuous_val.matrix_elem _ _).norm
  obtain ⟨M,hM⟩ := IsCompact.bddAbove_image A.property.2 hc.continuousOn
  refine ⟨M, fun t => ?_⟩
  obtain ⟨w,rfl⟩ := reciprocityHom_surjective F e t
  apply hM
  refine ⟨aWeil A.val w, subset_closure (Set.mem_range_self _), ?_⟩
  change ‖(A.val ((w,1),1)).val 0 0‖ = _
  rw [hd]
  rfl

theorem unique (h : BinaryWeight F e ψ χ) {η : QuasiCharacter F}
    (h' : BinaryWeight F e ψ η) : η = χ ∨ η = χ⁻¹ := by
  obtain ⟨A,hA,hd⟩ := h
  obtain ⟨B,hB,hd'⟩ := h'
  obtain ⟨C,hC⟩ := Quotient.exact (hA.trans hB.symm)
  have he (t) (j : Fin 2) :
      (C.val * !![(χ t : ℂ),0;0,(χ t : ℂ)⁻¹]) 0 j =
      (!![(η t : ℂ),0;0,(η t : ℂ)⁻¹] * C.val) 0 j := by
    obtain ⟨w,rfl⟩ := reciprocityHom_surjective F e t
    rw [← hd w 1 1, ← hd' w 1 1, ← Units.val_mul, ← Units.val_mul]
    exact congrArg (fun U : ComplexGL 2 => U.val 0 j) (hC ((w,1),1))
  by_cases h₀ : C.val 0 0 = 0
  · have h₁ : C.val 0 1 ≠ 0 := by
      intro h₁
      have hu := ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit).ne_zero
      simp [Matrix.det_fin_two,h₀,h₁] at hu
    right
    apply DFunLike.ext
    intro t
    apply Units.ext
    change (η t : ℂ) = ((χ t)⁻¹ : ℂˣ).val
    rw [Units.val_inv_eq_inv_val]
    apply mul_right_cancel₀ h₁
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using (he t 1).symm
  · left
    apply DFunLike.ext
    intro t
    apply Units.ext
    apply mul_right_cancel₀ h₀
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using (he t 0).symm

theorem trace_value (h : BinaryWeight F e ψ χ)
    (A : ARep nonarchimedean (localWeilGroup F) 2) (hA : aClassOf A = ψ.val)
    (w : localWeilGroup F) :
    LinearMap.trace ℂ _ (wdCoordinates.{0} 2 (aWeil A.val w).val) =
      (χ (reciprocityHom F e w) : ℂ) + (↑(χ (reciprocityHom F e w)) : ℂ)⁻¹ := by
  obtain ⟨B,hB,hd⟩ := h
  obtain ⟨C,hC⟩ := Quotient.exact (hA.trans hB.symm)
  have eq : C * A.val ((w,1),1) * C⁻¹ = B.val ((w,1),1) := by
    rw [show C * A.val ((w,1),1) = B.val ((w,1),1) * C from hC _, mul_inv_cancel_right]
  change LinearMap.trace ℂ _ (ULift.moduleEquiv.symm.conj (Matrix.toLin'
    (A.val ((w,1),1)).val)) = _
  rw [LinearMap.trace_conj', Matrix.trace_toLin'_eq, ← Matrix.trace_units_conj C,
    ← Units.val_mul, ← Units.val_mul, eq, hd, Matrix.trace_fin_two]
  rfl

end BinaryWeight

theorem binaryParameter : BinaryParameterStatement.{u} := by
  intro p _ F e ψ
  obtain ⟨χ,h⟩ := BinaryWeight.exists_weight e ψ
  refine ⟨h.both.1, h.both.2, ⟨χ,h⟩, ?_⟩
  intro η hη
  exact ⟨hη.norm_one, fun _ => hη.unique, hη.trace_value⟩

end Langlands.Endoscopy.Classification
