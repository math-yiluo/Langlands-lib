import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzRegularStableMatching
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates

/-! # Semisimplicity in the regular geometric charts -/

noncomputable section

open NumberField
open scoped BigOperators TensorProduct
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzDual

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzLocal

private theorem exists_conj_diagonal {F : Type*} [Field F] [IsAlgClosed F] {m : ℕ}
    (x : Matrix (Fin m) (Fin m) F) (hx : x.charpoly.Separable) :
    ∃ (g : (Matrix (Fin m) (Fin m) F)ˣ) (z : Fin m → F),
      (↑(g⁻¹) : Matrix (Fin m) (Fin m) F) * x * (↑g : Matrix (Fin m) (Fin m) F) =
        Matrix.diagonal z := by
  let l := x.charpoly.roots.toList
  have hs := IsAlgClosed.splits x.charpoly
  have hl : l.length = m := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let z (i : Fin m) : F := l.get (Fin.cast hl.symm i)
  have hlist : List.ofFn z = l :=
    (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get _)
  have hz : (Matrix.diagonal z).charpoly = x.charpoly := by
    rw [Matrix.charpoly_diagonal, ← List.prod_ofFn]
    change (List.ofFn ((fun t => Polynomial.X - Polynomial.C t) ∘ z)).prod = _
    rw [← List.map_ofFn, hlist, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (hs.eq_prod_roots_of_monic x.charpoly_monic).symm
  obtain ⟨g, hg⟩ := Langlands.BaseChange.exists_matrix_conj_of_charpoly_eq_of_separable
    x (Matrix.diagonal z) hx hz
  exact ⟨g⁻¹, z, by simpa only [inv_inv] using hg⟩

variable {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : GeometricChart c θ)

local notation "L" => PadicAlgCl p
local notation "Mat" => Matrix (Fin n) (Fin n) L
local notation "e" => AlgHom.id ℚ L

private def reverseTranspose (x : Mat) : Mat :=
  Matrix.reindexAlgEquiv L L Fin.revPerm x.transpose

private theorem reverseTranspose_mul (x y : Mat) :
    reverseTranspose (x * y) = reverseTranspose y * reverseTranspose x := by
  rw [reverseTranspose, Matrix.transpose_mul, map_mul]
  rfl

private theorem reverseTranspose_one : reverseTranspose (1 : Mat) = 1 := by
  simp [reverseTranspose]

private theorem reverseTranspose_apply (x : Mat) (k l : Fin n) :
    reverseTranspose x k l = x l.rev k.rev := rfl

private theorem reverseTranspose_reverseTranspose (x : Mat) :
    reverseTranspose (reverseTranspose x) = x := by
  ext k l
  simp only [reverseTranspose_apply, Fin.rev_rev]

/-- In the CM geometric charts a regular point is diagonalizable by a
similitude over the algebraic closure. -/
abbrev RegularChartSemisimpleStatement : Prop :=
  IsCMSection E K Φ →
  ∀ x : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple C x → IsSemisimple C x

theorem regularChartSemisimple : RegularChartSemisimpleStatement (Φ := Φ) C := by
  classical
  intro hsection x hx
  by_cases hn : 0 < n
  · let γ := baseGeometricPoints x
    let ε := cmFactorEmbeddingEquiv Φ hsection
    choose u z hu using fun v : E →+* ℝ =>
      exists_conj_diagonal (pointMatrices C e γ (Φ v)) (hx (Φ v))
    let M (i : K →+* ℂ) : Mat :=
      let a := (ε).symm i
      if a.2 then (u a.1 : Mat) else reverseTranspose ((↑((u a.1)⁻¹)) : Mat)
    have hM (v : E →+* ℝ) (b : Bool) :
        M (ε (v, b)) = if b then (u v : Mat) else reverseTranspose (↑((u v)⁻¹) : Mat) := by
      simp only [M, Equiv.symm_apply_apply]
    have hconj (v : E →+* ℝ) (b : Bool) :
        ComplexEmbedding.conjugate (ε (v, b)) = ε (v, !b) :=
      (cmFactorEmbeddingEquiv_cmSwap hsection (v, b)).symm
    let y := C.coordinates.symm M
    have hy : C.coordinates y = M := C.coordinates.apply_symm_apply _
    have hcoordinates (a : L ⊗[ℚ] A) : C.coordinatesOver e a = C.coordinates a := by
      change C.coordinates (AlgebraInvolution.changeCoefficients e a) = _
      rw [AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
    have hstar : ∀ i, C.coordinates (σ.rationalInvolution.baseChange L y) i =
        reverseTranspose (M (ComplexEmbedding.conjugate i)) := by
      intro i
      ext k l
      simpa only [reverseTranspose_apply, hcoordinates, hy] using
        C.coordinatesOver_involution e hn y i k l
    have hsim : y * σ.rationalInvolution.baseChange L y = 1 := by
      apply C.coordinates.injective
      rw [map_mul, map_one, hy]
      funext i
      obtain ⟨⟨v, b⟩, rfl⟩ := (ε).surjective i
      rw [Pi.mul_apply, Pi.one_apply, hstar, hconj, hM, hM]
      cases b
      · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        rw [← reverseTranspose_mul, (u v).mul_inv, reverseTranspose_one]
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          reverseTranspose_reverseTranspose]
        exact (u v).mul_inv
    let y' := σ.rationalInvolution.baseChange L y
    have hinv : y' * y = 1 := by
      apply C.coordinates.injective
      funext i
      have h := congrFun (congrArg C.coordinates hsim) i
      simp only [map_mul, Pi.mul_apply, map_one, Pi.one_apply] at h ⊢
      exact mul_eq_one_comm.mp h
    let g : GeometricPoints σ p := ⟨(⟨y, y', hsim, hinv⟩, 1),
      (σ.rationalInvolution.baseChange L).mem_similitudes_iff _ |>.mpr
        (by simpa only [Units.val_one, map_one] using hsim)⟩
    have hg : pointMatrices C e g = M := by
      simpa only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply] using hy
    have hU (v : E →+* ℝ) : pointMatrixUnit C e (Φ v) g = u v := by
      apply Units.ext
      change pointMatrices C e g (ε (v, true)) = ↑(u v)
      rw [hg, hM, ite_eq_left rfl]
    refine ⟨g, ?_⟩
    let w := g⁻¹ * γ * g
    have hd (v : E →+* ℝ) : (pointMatrices C e w (Φ v)).IsDiag := by
      simp only [w, pointMatrices_mul]
      rw [← pointMatrixUnit_val C e (Φ v) g⁻¹, map_inv, hU,
        show pointMatrices C e g (Φ v) = ↑(u v) from congrArg Units.val (hU v), hu]
      exact Matrix.isDiag_diagonal _
    intro i k l hkl
    change pointMatrices C e w i k l = 0
    obtain ⟨⟨v, b⟩, rfl⟩ := (ε).surjective i
    cases b
    · rw [pointMatrices_eq_multiplier_mul C e hn, hconj]
      have hdi : (pointMatrices C e w⁻¹ (Φ v)).IsDiag := by
        rw [← pointMatrixUnit_val, map_inv, Matrix.coe_units_inv, pointMatrixUnit_val,
          ← (hd v).diagonal_diag, Matrix.inv_diagonal]
        exact Matrix.isDiag_diagonal _
      change e _ * pointMatrices C e w⁻¹ (Φ v) l.rev k.rev = 0
      rw [hdi (Fin.rev_injective.ne hkl.symm), mul_zero]
    · exact hd v hkl
  · have hn₀ : n = 0 := Nat.eq_zero_of_not_pos hn
    exact ⟨1, fun _ k => Fin.elim0 (Fin.cast hn₀ k)⟩

end Langlands.Shimura.KottwitzLocal
