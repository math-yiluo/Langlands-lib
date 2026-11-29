import Langlands.Global.AdelicTruncationShellBounds
import Langlands.Global.AdelicTruncationSectorGeometry
import Langlands.GroupScheme.Rational.RelativeRealCorootProof

/-! # Simple-root bounds on a characteristic shell in an arbitrary norm chart -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace ArthurTruncation Langlands.LinearAlgebra

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin n → ℝ))

local notation "Id" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Sh" => characteristicShell fam.connectedReductive fam.maximalSplit fam.coroots

omit [NumberField F] in
/-- In any norm chart, all simple roots on a comparable shell are bounded above linearly
in the starting norm, and each root omitted by its Levi is bounded below by the sector margin. -/
def CharacteristicShellRootBoundsStatement : Prop :=
  ∀ T₀ : V fam.T, ∃ C > (0 : ℝ), ∀ δ : ℝ,
    ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ, ‖s‖ ≤ ‖t‖ →
    ∀ Q : Id, ∀ X ∈ Sh Q T₀ (eT.symm t) (eT.symm s),
      (∀ α ∈ Δ, eval fam.T α X ≤ C * (1 + ‖t‖)) ∧
      (∀ α ∈ Δ \ Q.val, δ * ‖t‖ < eval fam.T α X)

omit [NumberField F] in
set_option maxHeartbeats 2000000 in
theorem characteristicShellRootBounds : fam.CharacteristicShellRootBoundsStatement eT := by
  classical
  intro T₀
  let hT := fam.maximalSplit.isSplitSubtorus.1
  let : Finite (relativeWeylGroup fam.i) := fam.connectedReductive.finite_relativeWeylGroup fam.i fam.maximalSplit
  obtain ⟨_, B, hB⟩ := exists_relativeWeyl_realInnerProducts (i := fam.i) hT
  let := positiveFormCore B hB.1 hB.2.1
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := V fam.T)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (V fam.T))
  let := hT.finite_realCocharacterSpace
  let e := eT.symm.toLinearMap.toContinuousLinearMap
  let : Fintype Δ := ((ArthurRelative.finite_relativeRoots fam.connectedReductive fam.maximalSplit).subset
    (simpleRelativeRoots_subset_relativeRoots fam.i fam.ν)).fintype
  let a (α : Δ) := (eval fam.T α.val).toContinuousLinearMap
  let C₀ := 1 + ∑ α : Δ, ‖a α‖
  let C₁ := 1 + 2 * ‖e‖ + ‖T₀‖
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun α _ => (a α).opNorm_nonneg)
  have hC₁ : 0 < C₁ := by
    dsimp only [C₁]
    linarith [e.opNorm_nonneg, norm_nonneg T₀]
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, fun δ t ht s hs hst Q X hX => ?_⟩
  have hNorm := (cocharacterNorm_le_of_mem_characteristicChamber fam.connectedReductive fam.maximalSplit
    fam.coroots hB fam.generic (fam.coroots.realCorootSpan.add_mem ht.1 hs.1) hX.1).2
  change ‖X‖ ≤ ‖eT.symm t + eT.symm s‖ + ‖T₀‖ at hNorm
  have hBound : ‖X‖ ≤ C₁ * (1 + ‖t‖) := by
    have hts := e.le_opNorm (t + s)
    change ‖eT.symm (t + s)‖ ≤ ‖e‖ * ‖t + s‖ at hts
    have hadd : eT.symm (t + s) = eT.symm t + eT.symm s := map_add eT.symm.toLinearMap t s
    rw [hadd] at hts
    have hs' : ‖t + s‖ ≤ 2 * ‖t‖ := by linarith [norm_add_le t s]
    have he := mul_le_mul_of_nonneg_left hs' e.opNorm_nonneg
    dsimp only [C₁]
    nlinarith [e.opNorm_nonneg, norm_nonneg t, mul_nonneg (norm_nonneg T₀) (norm_nonneg t)]
  refine ⟨fun α hα => ?_, fun α hα => (ht.2 α hα.1).trans_lt ?_⟩
  · let α₀ : Δ := ⟨α, hα⟩
    have hEval := (le_abs_self (eval fam.T α X)).trans ((Real.norm_eq_abs _).symm.le.trans
      (show ‖eval fam.T α X‖ ≤ ‖a α₀‖ * ‖X‖ from (a α₀).le_opNorm X))
    have hA : ‖a α₀‖ ≤ C₀ := (Finset.single_le_sum (fun β _ => (a β).opNorm_nonneg)
      (Finset.mem_univ α₀)).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ ‖a α₀‖ * ‖X‖ := hEval
      _ ≤ C₀ * (C₁ * (1 + ‖t‖)) := mul_le_mul hA hBound (norm_nonneg _) hC₀.le
      _ = _ := by rw [mul_assoc]
  · exact eval_lt_of_mem_parabolicCharacteristicChamber fam.connectedReductive fam.maximalSplit
      fam.coroots fam.generic hX.2 hα

end Langlands.Global.StandardParabolicFamily
