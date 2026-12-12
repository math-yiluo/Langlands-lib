import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent of conjugation on a commutative geometric commutant -/

noncomputable section

open Langlands.BaseChange Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzLocal

variable {A S L : Type*} [Ring A] [Algebra ℚ A]
  [Field S] [Algebra ℚ S] [Field L] [Algebra ℚ L]
  [Algebra S L] [IsScalarTower ℚ S L]

local notation "P" R:max => (R ⊗[ℚ] A)
local notation "ι" => IsScalarTower.toAlgHom ℚ S L
local notation "ιA" => changeCoefficients (A := A) (IsScalarTower.toAlgHom ℚ S L)
local notation "uMap" => Units.map (ιA).toMonoidHom
local notation "Ad" v:max => unitConjugationAlgEquiv (F := L) v

private theorem exists_changeCoefficients_eq_of_galois_fixed [IsGalois S L]
    (z : P L) (hz : ∀ r : L ≃ₐ[S] L, changeCoefficients (r.toAlgHom.restrictScalars ℚ) z = z) :
    ∃ w : P S, ιA w = z := by
  classical
  let b := Module.Free.chooseBasis ℚ A
  have hrepr (f : S →ₐ[ℚ] L) (w : P S) (i : Module.Free.ChooseBasisIndex ℚ A) :
      (b.baseChange L).repr (changeCoefficients f w) i = f ((b.baseChange S).repr w i) := by
    induction w using TensorProduct.inductionOn with
    | tmul s a => simp [changeCoefficients_tmul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hreprL (r : L ≃ₐ[S] L) (w : P L) (i : Module.Free.ChooseBasisIndex ℚ A) :
      (b.baseChange L).repr (changeCoefficients (r.toAlgHom.restrictScalars ℚ) w) i =
        r ((b.baseChange L).repr w i) := by
    induction w using TensorProduct.inductionOn with
    | tmul s a =>
      simp only [changeCoefficients_tmul, Module.Basis.baseChange_repr_tmul, AlgHom.restrictScalars_apply]
      exact ((r.toAlgHom.restrictScalars ℚ).toLinearMap.map_smul (b.repr a i) s).symm
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  let C := (b.baseChange L).repr z
  have hC (i : Module.Free.ChooseBasisIndex ℚ A) : ∃ c : S, ι c = C i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro r
    rw [← hreprL r z i, hz r]
  choose a ha using hC
  refine ⟨∑ i ∈ C.support, a i • b.baseChange S i, ?_⟩
  calc
    _ = ∑ i ∈ C.support, C i • b.baseChange L i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ha i, Module.Basis.baseChange_apply, Module.Basis.baseChange_apply]
      simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
    _ = z := by
      simpa only [C, Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.baseChange L).linearCombination_repr z

/-- Conjugation of two units over a Galois extension descends on the source commutant
when the geometric commutant is commutative. -/
abbrev RegularCommutantConjugacyDescentStatement [IsGalois S L] (x y : (P S)ˣ) (g : (P L)ˣ) :
    Prop :=
  uMap y = g * uMap x * g⁻¹ →
  (∀ a b : P L, Commute a (ιA (x : P S)) → Commute b (ιA (x : P S)) → Commute a b) →
  ∀ z : P S, Commute z (x : P S) →
    ∃ w : P S, ιA w = (Ad g) (ιA z) ∧ Commute w (y : P S)

set_option maxHeartbeats 600000 in
/-- The descended conjugation is independent of the conjugating unit on the regular commutant. -/
theorem regularCommutantConjugacyDescent [IsGalois S L] (x y : (P S)ˣ) (g : (P L)ˣ) :
    RegularCommutantConjugacyDescentStatement x y g := by
  intro hxy hcomm z hz
  let X := uMap x
  let Y := uMap y
  let Z := ιA z
  have hZX : Commute Z (X : P L) := hz.map (ιA)
  have hXY : (Ad g) (X : P L) = (Y : P L) := (congrArg Units.val hxy).symm
  have hfix (r : L ≃ₐ[S] L) :
      changeCoefficients (A := A) (r.toAlgHom.restrictScalars ℚ) ((Ad g) Z) = (Ad g) Z := by
    let f := changeCoefficients (A := A) (r.toAlgHom.restrictScalars ℚ)
    let rU := Units.map f.toMonoidHom
    have hcomp : f.comp (ιA) = ιA := by
      rw [← changeCoefficients_comp]
      congr 1
      ext s
      exact r.commutes s
    have hf (w : P S) : f (ιA w) = ιA w := DFunLike.congr_fun hcomp w
    have hfU (w : (P S)ˣ) : rU (uMap w) = uMap w := Units.ext (hf (w : P S))
    have hYr : Y = rU g * X * (rU g)⁻¹ := by
      simpa only [X, Y, _root_.map_mul, map_inv, hfU] using congrArg rU hxy
    let q := g⁻¹ * rU g
    have hq : Commute q X := by
      simpa only [q, Commute, SemiconjBy, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        using congrArg (fun u => g⁻¹ * u * rU g) (hYr.symm.trans hxy)
    have hqZ : Commute (q : P L) Z := hcomm _ _ (congrArg Units.val hq.eq) hZX
    have hrg : rU g = g * q := by simp [q]
    have hconj : (Ad q) Z = Z := by
      change (q : P L) * Z * ((q⁻¹ : (P L)ˣ) : P L) = Z
      rw [hqZ.eq, mul_assoc, Units.mul_inv, mul_one]
    change f ((Ad g) Z) = (Ad g) Z
    calc
      _ = (Ad (rU g)) Z := by
        simp only [unitConjugationAlgEquiv_apply, _root_.map_mul, Z, hf]
        rfl
      _ = (Ad g) ((Ad q) Z) := by
        rw [hrg]
        simp only [unitConjugationAlgEquiv_apply, mul_inv_rev, Units.val_mul, mul_assoc]
      _ = _ := by rw [hconj]
  obtain ⟨w, hw⟩ := exists_changeCoefficients_eq_of_galois_fixed (S := S) ((Ad g) Z) hfix
  refine ⟨w, hw, ?_⟩
  apply changeCoefficients_injective (A := A) (ι).injective
  simp only [_root_.map_mul, hw, ← show (Y : P L) = ιA (y : P S) from rfl, ← hXY]
  exact (hZX.map (Ad g)).eq

end Langlands.Shimura.KottwitzLocal
