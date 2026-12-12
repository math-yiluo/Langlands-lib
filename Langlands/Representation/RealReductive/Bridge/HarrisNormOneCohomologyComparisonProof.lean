import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCohomologyComparisonStatement
import Langlands.Shimura.PEL.HarrisNormOnePairComparison
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyDegree
import Langlands.Shimura.Unitary.HarrisUnitaryFactorCohomology

/-! # Restriction and transport of Harris cohomology -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h b

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)
local notation "Q" => harrisUnitaryStabilizerPair n I C.distinguished
local notation "ι" => harrisNormOnePairInclusion D C

local notation "σ" => D.rationalInvolution
local notation "ξ" => (ℂ ⊗[L] W)

private theorem harris_tensor_positiveScalar (P : RealRepresentation.{u,v,w,h} D C)
    (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (hχ : KottwitzReal.HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hP : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹) (r : positiveRealScalars) :
    (P.compactAction.tprod (D.coefficientKRepresentation C ρ))
      (D.positiveRealScalarStabilizer C r) = 1 := by
  let c := scalarCentral σ r.val
  apply TensorProduct.ext'
  intro x y
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, Module.End.one_apply]
  have hx : P.compactAction (D.positiveRealScalarStabilizer C r) x = ((χ c : ℂ)⁻¹) • x := by
    apply Subtype.ext
    change P.linearAction c.val x.val = ((χ c : ℂ)⁻¹) • x.val
    rw [hP c x.val, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hy : D.coefficientKRepresentation C ρ (D.positiveRealScalarStabilizer C r) y =
      (χ c : ℂ) • y := hχ c y
  rw [hx, hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    inv_mul_cancel₀ (Units.ne_zero (χ c)), one_smul]

private theorem harris_tensor_splitLie (P : RealRepresentation.{u,v,w,h} D C)
    (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : KottwitzReal.HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hP : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹) :
    lieTensorRepresentation P.lie (D.coefficientLie ρ) (D.harrisSplitScalarLieGenerator C) = 0 := by
  let Z := D.harrisSplitScalarLieGenerator C
  obtain ⟨s, hξ, hPZ⟩ := harrisSplitInfinitesimalCharacter D C ρ χ P hirr hχ hP
  change -(D.coefficientLie ρ Z).dualMap = s • 1 at hξ
  change P.lie Z = s • 1 at hPZ
  have hy (y : ξ) : D.coefficientLie ρ Z y = (-s) • y := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    have he := LinearMap.congr_fun (LinearMap.congr_fun hξ φ) y
    change -(φ (D.coefficientLie ρ Z y)) = s * φ y at he
    simp only [map_sub, map_smul, smul_eq_mul, neg_mul, ← he, neg_neg, sub_self]
  have hx (x : P.finitePart.toSubmodule) : P.lie Z x = s • x := LinearMap.congr_fun hPZ x
  change lieTensorRepresentation P.lie (D.coefficientLie ρ) Z = 0
  apply TensorProduct.ext'
  intro x y
  rw [lieTensorRepresentation_tmul, LinearMap.zero_apply, hx, hy,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, add_neg_cancel, zero_smul]

set_option maxHeartbeats 800000 in
/-- The tensor actions descend through the split projection, and the two
cohomology calculations are then related by the matrix-pair isomorphism. -/
theorem harrisNormOneCohomologyComparison :
    HarrisNormOneCohomologyComparisonStatement.{u,v,w,a,h,b} D C ρ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro P χ hirr hχ hP eK eL hK hAd V F _ _ _ _ κV dV κF dF v f hvK hvL hfK hfL
  let p : (S).harishChandraPair.RelativePairHom Q := {
    groupHom := eK.toMonoidHom
    lieHom := eL.toLieHom
    map_kAlgebra := fun X hX => (hK X).mp hX
    map_ad := hAd }
  let j : (Q).RelativePairHom (S).harishChandraPair := {
    groupHom := eK.symm.toMonoidHom
    lieHom := eL.symm.toLieHom
    map_kAlgebra := fun X hX => (hK (eL.symm X)).mpr
      (by rw [eL.apply_symm_apply]; exact hX)
    map_ad := fun k X => by
      apply eL.injective
      change eL (eL.symm ((Q).ad k X)) = eL ((S).harishChandraPair.ad (eK.symm k) (eL.symm X))
      rw [hAd, eK.apply_symm_apply, eL.apply_symm_apply, eL.apply_symm_apply] }
  let α := P.compactAction.tprod (D.coefficientKRepresentation C ρ)
  let π := lieTensorRepresentation P.lie (D.coefficientLie ρ)
  let αQ := α.comp (ι).groupHom
  let πQ := π.comp (ι).lieHom
  let αS := αQ.comp p.groupHom
  let πS := πQ.comp p.lieHom
  have eSplit (q : ℕ) := D.harrisNormOneRelativeCohomologyEquiv C
    (Nat.zero_lt_of_lt C.rank_gt_one) α π
      (harris_tensor_positiveScalar D C ρ P χ hχ hP)
      (harris_tensor_splitLie D C ρ P χ hirr hχ hP) q
  have ePair (q : ℕ) : (S).harishChandraPair.cohomology αS πS q ≃ₗ[ℂ]
      (Q).cohomology αQ πQ q := by
    refine cohomologyEquivOfSplitProjection p (fun _ => rfl) (fun _ => rfl) j ?_ ?_ ?_ ?_ q
    · intro k
      change αQ k = αQ (eK (eK.symm k))
      rw [eK.apply_symm_apply]
    · intro X
      change πQ X = πQ (eL (eL.symm X))
      rw [eL.apply_symm_apply]
    · exact eL.apply_symm_apply
    · intro X
      change X - eL.symm (eL X) ∈ (S).kAlgebra
      rw [eL.symm_apply_apply, sub_self]
      exact LieSubalgebra.zero_mem _
  let A₁ := κV.tprod κF
  let L₁ := lieTensorRepresentation dV dF
  let eT := TensorProduct.congr v f
  let fT : coefficientIntertwiners A₁ L₁ αS πS := by
    refine ⟨eT.toLinearMap, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩
    · intro k x
      induction x using TensorProduct.inductionOn with
      | tmul x y =>
        change eT (A₁ k (x ⊗ₜ[ℂ] y)) = α ((ι).groupHom (eK k)) (eT (x ⊗ₜ[ℂ] y))
        simp only [A₁, α, Representation.tprod_apply, TensorProduct.map_tmul,
          eT, TensorProduct.congr_tmul, hvK, hfK]
      | add x y hx hy => simp only [map_add, hx, hy]
    · intro X x
      induction x using TensorProduct.inductionOn with
      | tmul x y =>
        change eT (L₁ X (x ⊗ₜ[ℂ] y)) = π ((ι).lieHom (eL X)) (eT (x ⊗ₜ[ℂ] y))
        simp only [L₁, π, lieTensorRepresentation_tmul, map_add,
          eT, TensorProduct.congr_tmul, hvL, hfL]
      | add x y hx hy => simp only [map_add, hx, hy]
  have eValues (q : ℕ) : (S).harishChandraPair.cohomology A₁ L₁ q ≃ₗ[ℂ]
      (S).harishChandraPair.cohomology αS πS q :=
    (S).harishChandraPair.cohomologyEquivOfValues fT eT.injective
      (fun _ _ _ x => ⟨eT.symm _, eT.apply_symm_apply _⟩) q
  let e (q : ℕ) : relativeCohomology D C ρ P q ≃ₗ[ℂ]
      (S).cohomologyWithCoefficients κV dV κF dF q :=
    (eSplit q).trans ((ePair q).symm.trans (eValues q).symm)
  refine ⟨fun q => ⟨e q⟩, ?_⟩
  let constantMatrices : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] HarrisUnitaryLieAlgebra n I := {
    toFun M := HarrisUnitaryLieAlgebra.mk (fun _ => M)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hinj : Function.Injective constantMatrices := fun _ _ he =>
    congrArg (fun M : HarrisUnitaryLieAlgebra n I => M.matrices C.distinguished) he
  have hdim : 2 * (n - 1) ≤ Module.finrank ℂ (S).complexLieAlgebra := by
    have hmat := LinearMap.finrank_le_finrank_of_injective
      (f := eL.symm.toLinearEquiv.toLinearMap.comp constantMatrices) (eL.symm.injective.comp hinj)
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hmat
    have hn : 2 ≤ n := C.rank_gt_one
    exact ((Nat.mul_le_mul_left 2 (Nat.sub_le n 1)).trans
      (Nat.mul_le_mul_right n hn)).trans hmat
  unfold eulerPoincare RealReductiveGroup.eulerPoincare
  calc
    _ = ∑ q ∈ Finset.range (Module.finrank ℂ (S).complexLieAlgebra + 1),
        (-1 : ℂ) ^ q * (Module.finrank ℂ (relativeCohomology D C ρ P q) : ℂ) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hdim)) ?_
      intro q _ hq
      have hd : 2 * (n - 1) < q := by
        simp only [Finset.mem_range, not_lt] at hq
        exact hq
      let : Subsingleton (relativeCohomology D C ρ P q) :=
        subsingleton_relativeCohomology_of_degree D C ρ P hd
      simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    _ = _ := Finset.sum_congr rfl fun q _ => by rw [(e q).finrank_eq]

end Langlands.RealReductive.Bridge
