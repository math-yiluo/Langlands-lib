import Langlands.GroupScheme.Rational.GeneralLinearProductWeyl
import Langlands.GroupScheme.Rational.WeylCharacterIntegralShift

/-! # The Weyl character identity in product diagonal coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.DominantTriangular
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinearProduct

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I] (k : Type u) [Field k]

local notation "R" => CommRingCat.of k
local notation "coords" => Option (I × Fin n)
local notation "T" => diagonalFactorTorus n I R
local notation "G" => groupScheme n I R
local notation "C" => splitTorus.characterLatticeEquiv k coords
local notation "P" => diagonalRootDatum n I k
local notation "W" => (I → Equiv.Perm (Fin n))
local notation "S₀" => Over.mk (𝟙 (Spec R))
local notation "U" => Units.mapEquiv (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv

/-- Diagonal rational coordinates with their values in the ground field's units. -/
def diagonalRationalTorusCoordinates : rationalPoints (T).toGrp ≃* (coords → kˣ) :=
  (splitTorus.pointsEquiv coords S₀).trans (MulEquiv.piCongrRight fun _ => U)

omit [DecidableEq I] in
private theorem rationalCharacterEval_diagonal (s : rationalPoints (T).toGrp)
    (χ : characterLattice T) :
    (rationalCharacterEval ((rationalCharacters.equivCharacterLattice (T)).symm χ) s : k) =
      ∏ a, (diagonalRationalTorusCoordinates n I k s a : k) ^ (C) χ a := by
  have h := splitTorus.pointsEquiv_characterLatticeEquiv_symm k coords ((C) χ) s
  rw [AddEquiv.symm_apply_apply] at h
  change ((U) (Gm.pointsEquiv (Spec R) S₀
    (s ≫ (CommGroupScheme.groupHom χ).hom.hom)) : k) = _
  rw [h, map_prod]
  simp [diagonalRationalTorusCoordinates, Units.val_zpow_eq_zpow_val]

/-- The product alternant of a family of integral diagonal exponents. -/
def diagonalAlternant (a : coords → ℤ) (t : coords → kˣ) : k :=
  (t none : k) ^ a none *
    ∑ w : W, (∏ i, ((Equiv.Perm.sign (w i) : ℤ) : k)) *
      ∏ i, ∏ j, (t (some (i, (w i).symm j)) : k) ^ a (some (i, j))

/-- The integral shift with decreasing exponents in each block and zero scalar exponent. -/
def diagonalWeylShift : characterLattice T :=
  (C).symm (fun a => a.elim 0 fun p => (p.2.rev.val : ℤ))

theorem diagonalWeylShift_coroot (a : DiagonalRootIndex n I)
    (ha : a.2.val.2.val = a.2.val.1.val + 1) :
    (P).toLinearMap (diagonalWeylShift n I k) ((P).coroot a) = 1 := by
  change (P).coroot' a (diagonalWeylShift n I k) = 1
  rw [diagonalRootDatum_coroot', diagonalWeylShift, AddEquiv.apply_symm_apply]
  simp only [Option.elim_some, Fin.val_rev]
  have h₁ := a.2.val.1.isLt
  have h₂ := a.2.val.2.isLt
  omega

variable [IsAlgClosed k] [CharZero k]

theorem rationalAlternant_diagonal (B : (P).Base) (χ : characterLattice T)
    (s : rationalPoints (T).toGrp) :
    (diagonalSplitPinning n I k B).rationalAlternant s χ =
      diagonalAlternant n I k ((C) χ) (diagonalRationalTorusCoordinates n I k s) := by
  let t := diagonalRationalTorusCoordinates n I k s
  let e : W ≃ reflectionGroup (diagonalSplitPinning n I k B).rootDatum :=
    (Equiv.inv W).trans (diagonalWeylGroupEquiv n I k).toEquiv
  let _ := Fintype.ofFinite (reflectionGroup (diagonalSplitPinning n I k B).rootDatum)
  rw [SplitPinning.rationalAlternant_eq_finsum, finsum_eq_sum_of_fintype,
    diagonalAlternant, Finset.mul_sum]
  refine (Fintype.sum_equiv e _ _ fun w => ?_).symm
  change (t none : k) ^ (C) χ none *
      ((∏ i, ((Equiv.Perm.sign (w i) : ℤ) : k)) *
        ∏ i, ∏ j, (t (some (i, (w i).symm j)) : k) ^ (C) χ (some (i, j))) =
    ((LinearMap.det (diagonalPermutationAction n I k w⁻¹).toLinearMap : ℤ) : k) *
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm
        (diagonalPermutationAction n I k w⁻¹ χ)) s : k)
  rw [det_diagonalPermutationAction, Int.cast_prod, rationalCharacterEval_diagonal,
    characterLatticeEquiv_diagonalPermutationAction, Fintype.prod_option, Fintype.prod_prod_type]
  simp only [Pi.inv_apply, Equiv.Perm.sign_inv, Function.comp_apply]
  have hp :
      (∏ i, ∏ j, (t (some (i, j)) : k) ^ (C) χ (some (i, w i j))) =
        ∏ i, ∏ j, (t (some (i, (w i).symm j)) : k) ^ (C) χ (some (i, j)) := by
    refine Finset.prod_congr rfl fun i _ => Fintype.prod_equiv (w i) _ _ fun j => ?_
    rw [Equiv.symm_apply_apply]
  change _ = _ * ((t none : k) ^ (C) χ none *
    ∏ i, ∏ j, (t (some (i, j)) : k) ^ (C) χ (some (i, w i j)))
  rw [hp]
  ac_rfl

/-- On the product diagonal torus, the signed shifted alternant times the trace
is the alternant of the shifted highest weight. -/
abbrev DiagonalWeylCharacterTraceStatement (B : (P).Base) : Prop :=
  (∀ a : DiagonalRootIndex n I, a ∈ B.support → a.2.val.2.val = a.2.val.1.val + 1) →
    ∀ (m : ℕ) (r : MatrixRepresentation (G) (Fin m)) (lam : characterLattice T)
      (s : rationalPoints (T).toGrp), (diagonalSplitPinning n I k B).IsHighestWeight r lam →
      let t := diagonalRationalTorusCoordinates n I k s
      let δ := diagonalWeylShift n I k
      diagonalAlternant n I k ((C) δ) t *
        Matrix.trace (r.rationalMatrix (s ≫ (diagonalFactorInclusion n I R).hom.hom) :
          Matrix (Fin m) (Fin m) k) = diagonalAlternant n I k ((C) (lam + δ)) t

theorem diagonalWeylCharacterTrace (B : (P).Base) :
    DiagonalWeylCharacterTraceStatement n I k B := by
  intro hB m r lam s hlam
  let p := diagonalSplitPinning n I k B
  have hδ (a : B.support) :
      (P).toLinearMap (diagonalWeylShift n I k) ((P).coroot a.val) = 1 :=
    diagonalWeylShift_coroot n I k a.val (hB a.val a.property)
  have h := (p).weylCharacterIntegralShiftTrace (diagonalWeylShift n I k) hδ m r lam s hlam
  rw [rationalAlternant_diagonal, rationalAlternant_diagonal] at h
  exact h

end Langlands.GroupScheme.GeneralLinearProduct
