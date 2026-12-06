import Langlands.Representation.Archimedean.CircleWeightDifferential
import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights

/-! # Diagonal circles across the archimedean factors of the Harris pair -/

noncomputable section

open scoped BigOperators
open Langlands.Archimedean Module

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "U" => HarrisUnitaryGroup n I d
local notation "K" => harrisUnitaryCompact n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "𝔲" => HarrisUnitaryLieAlgebra n I

private def diagonalCircle (c : I → Fin n → ℤ) : Circle →* M where
  toFun z i := Matrix.diagonal (fun j => ((z ^ c i j : Circle) : ℂ))
  map_one' := funext fun i => by simp [Matrix.diagonal_one]
  map_mul' z z' := funext fun i => by
    simp [Pi.mul_apply, Matrix.diagonal_mul_diagonal, mul_zpow]

private theorem diagonalCircle_mem_unitary (c : I → Fin n → ℤ) (z : Circle) :
    (diagonalCircle c).toHomUnits z ∈ (harrisArchimedeanInvolution n I d).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext i
  change diagonalCircle c z i *
    signatureAdjoint n (if i = d then n - 1 else n) (diagonalCircle c z i) = 1
  simp only [diagonalCircle, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext j
  change ((z ^ c i j : Circle) : ℂ) * starRingEnd ℂ ((z ^ c i j : Circle) : ℂ) = 1
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private def unitaryDiagonalCircle (c : I → Fin n → ℤ) : Circle →* U :=
  (diagonalCircle c).toHomUnits.codRestrict _ (diagonalCircle_mem_unitary d c)

private theorem unitaryDiagonalCircle_mem_compact (c : I → Fin n → ℤ) (z : Circle) :
    unitaryDiagonalCircle d c z ∈ harrisUnitaryCompact n I d := by
  change (harrisArchimedeanInvolution n I d).unitaryInclusion (unitaryDiagonalCircle d c z) ∈
    harrisKInfinity n I d
  rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨w, rfl⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext i
    let h := correctedComplexHom n (if i = d then n - 1 else n) (w : ℂ)
    change h * diagonalCircle c z i = diagonalCircle c z i * h
    simp only [h, correctedComplexHom_apply, diagonalCircle, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.diagonal_mul_diagonal, mul_comm]
  · change _ * (1 : ℝˣ) = 1 * _
    simp

/-- The diagonal circle with independently specified exponents at every
archimedean factor of the Harris compact stabilizer. -/
def harrisUnitaryCompactDiagonalCircle (c : I → Fin n → ℤ) : Circle →* K :=
  (unitaryDiagonalCircle d c).codRestrict _ (unitaryDiagonalCircle_mem_compact d c)

theorem harrisUnitaryCompactDiagonalCircle_apply_matrix (c : I → Fin n → ℤ) (z : Circle) (i : I) :
    ((harrisUnitaryCompactDiagonalCircle d c z).val.val : M) i =
      Matrix.diagonal (fun j => ((z ^ c i j : Circle) : ℂ)) :=
  rfl

/-- The two diagonal circles with the same distinguished exponents act
identically on the tangent quotient. -/
theorem harrisUnitaryTangentAction_comp_diagonalCircle (c : I → Fin n → ℤ) (z : Circle) :
    (Q).tangentAction (harrisUnitaryCompactDiagonalCircle d c z) =
      (Q).tangentAction (harrisUnitaryCompactCircle d (c d) z) := by
  apply LinearMap.ext
  intro x
  obtain ⟨X, rfl⟩ := (Q).kAlgebra.toSubmodule.mkQ_surjective x
  rw [HarishChandraPair.tangentAction_apply_mkQ, HarishChandraPair.tangentAction_apply_mkQ]
  let g := harrisUnitaryCompactDiagonalCircle d c z
  let g' := harrisUnitaryCompactCircle d (c d) z
  let Y := HarrisUnitaryGroup.adjoint n I d g.1 X
  let Y' := HarrisUnitaryGroup.adjoint n I d g'.1 X
  change Submodule.Quotient.mk Y = (Submodule.Quotient.mk Y' : 𝔲 ⧸ (Q).kAlgebra.toSubmodule)
  apply (Submodule.Quotient.eq (Q).kAlgebra.toSubmodule).mpr
  have hmat (w : Circle) :
      ((harrisUnitaryCompactDiagonalCircle d c w).val.val : M) d =
        ((harrisUnitaryCompactCircle d (c d) w).val.val : M) d := by
    rw [harrisUnitaryCompactDiagonalCircle_apply_matrix, harrisUnitaryCompactCircle_apply_matrix,
      ite_eq_left rfl]
  have hval : Y.matrices d = Y'.matrices d := by
    change ((g.val.val : M) d) * X.matrices d * (((g⁻¹).val.val : M) d) =
      ((g'.val.val : M) d) * X.matrices d * (((g'⁻¹).val.val : M) d)
    dsimp only [g, g']
    rw [← map_inv, ← map_inv, hmat z, hmat z⁻¹]
  change (Y.matrices d - Y'.matrices d) * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * (Y.matrices d - Y'.matrices d)
  rw [hval, sub_self, zero_mul, mul_zero]

/-- The exterior action of the diagonal circle depends only on the
distinguished exponents. -/
theorem harrisUnitaryTangentExteriorAction_comp_diagonalCircle (c : I → Fin n → ℤ)
    (q : ℕ) (z : Circle) :
    (Q).tangentExteriorAction q (harrisUnitaryCompactDiagonalCircle d c z) =
      (Q).tangentExteriorAction q (harrisUnitaryCompactCircle d (c d) z) :=
  congrArg (exteriorPower.map q) (harrisUnitaryTangentAction_comp_diagonalCircle d c z)

/-- The tangent curve of a diagonal circle at the identity has diagonal
entries `I` times the exponents. -/
theorem isHarrisUnitaryTangent_diagonalCircle (c : I → Fin n → ℤ) :
    IsHarrisUnitaryTangent (fun t => (harrisUnitaryCompactDiagonalCircle d c (Circle.exp t)).val)
      (Complex.I • HarrisUnitaryLieAlgebra.mk (Kostant.productDiagonalGrading (fun i j => (c i j : ℝ)))) := by
  constructor
  · change (harrisUnitaryCompactDiagonalCircle d c (Circle.exp 0)).val = (1 : U)
    rw [Circle.exp_zero, map_one]
    rfl
  intro i a b
  simp only [harrisUnitaryCompactDiagonalCircle_apply_matrix, HarrisUnitaryLieAlgebra.matrices_smul,
    HarrisUnitaryLieAlgebra.matrices_mk, Kostant.productDiagonalGrading, Pi.smul_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq, smul_eq_mul, Complex.ofReal_intCast]
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul
      (Complex.I * (c i a : ℂ))).cexp
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (c i a : ℂ) * t))
        (Complex.I * (c i a : ℂ)) 0 := by
      simpa using h
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change ((Circle.exp t ^ c i a : Circle) : ℂ) = Complex.exp (Complex.I * (c i a : ℂ) * t)
    rw [← Circle.exp_intCast_mul, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
    congr 1
    ring
  · simp only [Matrix.diagonal_apply_ne _ hab, smul_zero]
    exact hasDerivAt_const _ _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Restriction of a differentiated unitary representation to the diagonal
circle has the product diagonal grading as normalized differential. -/
theorem hasCircleDifferential_harrisUnitaryCompactDiagonalCircle
    {ρ : Representation ℂ U V} {ξ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (c : I → Fin n → ℤ) :
    HasCircleDifferential (ρ.comp ((K).subtype.comp (harrisUnitaryCompactDiagonalCircle d c)))
      (ξ (HarrisUnitaryLieAlgebra.mk (Kostant.productDiagonalGrading (fun i j => (c i j : ℝ))))) := by
  intro v ℓ
  have h := hξ _ _ (isHarrisUnitaryTangent_diagonalCircle d c) v ℓ
  rw [map_smul, LinearMap.smul_apply] at h
  exact h

/-- For finitely many places and pairwise distinct exponents within each
place, a highest weight vector of an irreducible differential, for the
positive roots ordered by the exponents, generates the extremal weight space
of the diagonal circle. -/
theorem harrisUnitaryCompactDiagonalCircle_top_of_highestWeight [Fintype I]
    {ρ : Representation ℂ U V} {ξ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (hirr : IsIrreducibleLieRepresentation ξ)
    {c : I → Fin n → ℤ} (hc : ∀ i, Function.Injective (c i))
    {wt : I → Fin n → ℂ} {v : V}
    (hv : Kostant.IsProductHighestWeightVectorFor (n := fun _ => n) ξ
      (fun i j => (c i j : ℝ)) wt v) :
    ∃ l : ℤ, (∑ i, ∑ j, wt i j * (c i j : ℂ)) = (l : ℂ) ∧
      circleWeightSpace (fun z => ρ (harrisUnitaryCompactDiagonalCircle d c z).val) l =
        Submodule.span ℂ {v} ∧
      ∀ m > l, circleWeightSpace (fun z => ρ (harrisUnitaryCompactDiagonalCircle d c z).val) m = ⊥ := by
  let θ := ρ.comp ((K).subtype.comp (harrisUnitaryCompactDiagonalCircle d c))
  let A := ξ (HarrisUnitaryLieAlgebra.mk (Kostant.productDiagonalGrading (fun i j => (c i j : ℝ))))
  let lam := ∑ i, ∑ j, wt i j * (c i j : ℂ)
  have hθ : HasCircleDifferential θ A := hasCircleDifferential_harrisUnitaryCompactDiagonalCircle d hξ c
  have hc' (i : I) : Function.Injective (fun j => (c i j : ℝ)) := by
    intro a b hab
    apply hc i
    change (c i a : ℝ) = (c i b : ℝ) at hab
    exact_mod_cast hab
  have h := Kostant.productDiagonalGrading_eigenspaces (n := fun _ => n) ξ hirr hc' hv
  have htop : A.eigenspace lam = Submodule.span ℂ {v} ∧
      ∀ μ : ℂ, lam.re < μ.re → A.eigenspace μ = ⊥ := by
    dsimp only at h
    simp only [Complex.ofReal_intCast] at h
    exact h
  have hmem : v ∈ A.eigenspace lam := htop.1.symm ▸ Submodule.mem_span_singleton_self v
  obtain ⟨l, hl⟩ := hθ.exists_int_of_eigen hv.1 (Module.End.mem_eigenspace_iff.mp hmem)
  change ∃ l : ℤ, lam = (l : ℂ) ∧
    circleWeightSpace (fun z => θ z) l = Submodule.span ℂ {v} ∧
    ∀ m > l, circleWeightSpace (fun z => θ z) m = ⊥
  refine ⟨l, hl, ?_, ?_⟩
  · rw [hθ.circleWeightSpace_eq_eigenspace, ← hl, htop.1]
  · intro m hm
    rw [hθ.circleWeightSpace_eq_eigenspace]
    apply htop.2
    rw [hl, Complex.intCast_re, Complex.intCast_re]
    exact_mod_cast hm

end Langlands.Shimura
