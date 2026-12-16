import Langlands.Endoscopy.Parameter.TensorWeights
import Langlands.Endoscopy.Parameter.InfinitesimalPairs

/-! # Infinitesimal constituents of a tensor with an Arthur factor -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind GlobalGL Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ν : WeilNorm G) {m n : ℕ+}

/-- The character of the `j`th monomial in the Arthur factor on the norm diagonal. -/
def WeilNorm.arthurWeight (n : ℕ+) (j : Fin n) : G →ₜ* ℂˣ :=
  ν.halfCharacter ^ ((n.val : ℤ) - 1 - 2 * j.val)

theorem WeilNorm.arthurWeight_apply (n : ℕ+) (j : Fin n) (w : G) :
    (ν.arthurWeight n j w : ℂ) =
      (ν.half w : ℂ) ^ (n.val - 1 - j.val) * (ν.half w : ℂ)⁻¹ ^ j.val := by
  let ev : (G →ₜ* ℂˣ) →* ℂˣ := { toFun := fun χ => χ w, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change (ev (ν.halfCharacter ^ ((n.val : ℤ) - 1 - 2 * j.val)) : ℂ) = _
  have he : (n.val : ℤ) - 1 - 2 * j.val = ((n.val - 1 - j.val : ℕ) : ℤ) - j.val := by omega
  rw [map_zpow, he, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    ← inv_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  rfl

open Polynomial in
theorem arthurEntry_diagonal (n : ℕ+) (w : G) (r s : Fin n) :
    arthurEntry n (ν.diagonal w) r s = if r = s then (ν.arthurWeight n r w : ℂ) else 0 := by
  have h00 : (ν.diagonal w).val 0 0 = (ν.half w : ℂ) := rfl
  have h01 : (ν.diagonal w).val 0 1 = 0 := rfl
  have h10 : (ν.diagonal w).val 1 0 = 0 := rfl
  have h11 : (ν.diagonal w).val 1 1 = (ν.half w : ℂ)⁻¹ := rfl
  rw [arthurEntry, h00, h01, h10, h11, map_zero, zero_mul, add_zero, zero_add, mul_pow,
    ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  simp only [Fin.val_inj]
  split_ifs with h
  · subst s
    exact (ν.arthurWeight_apply n r w).symm
  · rfl

theorem wdWeil_matrixContinuous (φ : LRep nonarchimedean G m) :
    (matrixObject (wdWeil ν φ)).IsContinuous := by
  let V := Fin m → ℂ
  let := moduleTopology ℂ (Module.End ℂ V)
  let := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
  let : IsModuleTopology ℂ (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (IsModuleTopology ℂ (Fin m → Fin m → ℂ))
  exact (IsModuleTopology.continuous_of_linearMap
    (Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)).toLinearMap).comp (wdWeil_continuous ν φ)

theorem diagonalWeil_tensor (φ : LRep nonarchimedean G m)
    (A : ARep nonarchimedean G (m.val * n.val)) (h : TensorFormula m n φ A.val) :
    matrixConstituents (diagonalWeil A ν) =
      ∑ r : Fin n, (matrixConstituents (wdWeil ν φ)).map (twistBasisEquiv (ν.arthurWeight n r)) := by
  apply matrixConstituents_tensor _ _ _ (diagonalWeil_continuous ν A) (wdWeil_matrixContinuous ν φ)
  intro w i j r s
  exact (h (w,ν.diagonal w) (ν.diagonal w) i j r s).trans
    (congrArg (fun z => (wdWeil ν φ w).val i j * z) (arthurEntry_diagonal ν n w r s))

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (s : QuadraticWeilLift F E) (b : IrreducibleBasis.{u,0} (weilSubgroup F E))
    (hb : s.conjugateDual b = b)

theorem infinitesimalClasses_tensor (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (A : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val)) (h : TensorFormula m n φ A.val)
    (hφ : matrixConstituents (wdWeil (artinNorm F E) φ) = {b}) :
    infinitesimalClasses (aClassOf A) = (s.weilWeightString b hb n).classes := by
  change matrixConstituents (diagonalWeil A (artinNorm F E)) = _
  rw [diagonalWeil_tensor (artinNorm F E) φ A h, hφ, Packet.WeightString.classes]
  apply Finset.sum_congr rfl
  intro r _
  exact Multiset.map_singleton _ _

theorem infinitesimalClasses_swap {d : ℕ} (Y : AClass nonarchimedean (weilSubgroup F E) d) :
    infinitesimalClasses (swapClass Y) = infinitesimalClasses Y :=
  Quotient.inductionOn Y fun _ => rfl

end Langlands.Endoscopy.Parameter
