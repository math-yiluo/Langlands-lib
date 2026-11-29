import Langlands.HarmonicAnalysis.UnitConjugation.FiniteSplitProductDescent
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood

/-! # A finite scalar-extension chart diagonalizing a regular Cartan -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Algebra.TensorProduct Matrix Module
open scoped TensorProduct

universe u v

private theorem matrix_eq_diagonal_of_commute_diagonal {K : Type u} [Field K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (a : ι → K) (ha : Function.Injective a)
    (M : Matrix ι ι K) (h : M * diagonal a = diagonal a * M) : M = diagonal (diag M) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [diagonal_apply_ne _ hij]
    have he := congrArg (fun N : Matrix ι ι K => N i j) h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (a i)] at he
    have hz : M i j * (a j - a i) = 0 := by rw [mul_sub, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))

private theorem mul_single_eq_single_mul_of_eigenvalue_eq {K : Type u} [Field K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (a : ι → K) {i j : ι} (h : a i = a j) :
    single i j (1 : K) * diagonal a = diagonal a * single i j (1 : K) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  by_cases hk : i = k
  · subst k
    by_cases hl : j = l
    · subst l
      simp [h]
    · simp [hl]
  · simp [hk]

/-- A regular Cartan in a finite-dimensional semisimple characteristic-zero
algebra admits a single finite scalar-extension chart that diagonalizes all
of its regular points with distinct entries in each factor. -/
def FiniteCartanDiagonalChartProperty (F : Type u) [Field F] (A : Type v) [Ring A]
    [Algebra F A] [FiniteDimensional F A] : Prop :=
  ∀ x ∈ regularSet F A,
    ∃ (m : ℕ) (d : Fin m → ℕ) (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)),
      ∃ e : L.toIntermediateField ⊗[F] A ≃ₐ[L.toIntermediateField]
        SplitMatrixProduct L.toIntermediateField d,
      ∀ y ∈ regularSet F A, Commute x y →
        ∃ a : ∀ i, Fin (d i) → L.toIntermediateField,
          (∀ i, Function.Injective (a i)) ∧
          e ((1 : L.toIntermediateField) ⊗ₜ[F] y) = fun i => diagonal (a i)

/-- A regular Cartan in a finite-dimensional semisimple characteristic-zero
algebra admits a single finite scalar-extension chart that diagonalizes all
of its regular points with distinct entries in each factor. -/
def FiniteCartanDiagonalChartStatement (F : Type u) [Field F] [CharZero F] (A : Type v) [Ring A]
    [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A] : Prop :=
  ∀ x ∈ regularSet F A,
    ∃ (m : ℕ) (d : Fin m → ℕ) (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)),
      ∃ e : L.toIntermediateField ⊗[F] A ≃ₐ[L.toIntermediateField]
        SplitMatrixProduct L.toIntermediateField d,
      ∀ y ∈ regularSet F A, Commute x y →
        ∃ a : ∀ i, Fin (d i) → L.toIntermediateField,
          (∀ i, Function.Injective (a i)) ∧
          e ((1 : L.toIntermediateField) ⊗ₜ[F] y) = fun i => diagonal (a i)

set_option maxHeartbeats 800000 in
theorem finiteCartanDiagonalChart {F : Type u} [Field F] [CharZero F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A] :
    FiniteCartanDiagonalChartStatement F A := by
  classical
  intro x hx
  let E := AlgebraicClosure F
  let R := E ⊗[F] A
  let xE : R := (1 : E) ⊗ₜ[F] x
  have : IsSemisimpleRing R := Langlands.Algebra.semisimpleScalarExtension F E A inferInstance
    (Or.inl inferInstance)
  have hxE : xE ∈ regularSet E R := (regularScalarExtension F E A).2 x |>.mpr hx
  obtain ⟨m, d, _, ⟨e₀⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed E R
  obtain ⟨a, e, ha, hxe⟩ := (regularMatrixProduct E R (Fin m) d e₀).2 xE hxE
  obtain ⟨L₀, f, hf⟩ := finiteSplitProductDescent (F := F) (A := A) (E := E) e
  let L := L₀.toIntermediateField
  let T := L ⊗[F] A
  let xL : T := (1 : L) ⊗ₜ[F] x
  let z (i : Fin m) (j : Fin (d i)) : L := f xL i j j
  have hz (i : Fin m) (j : Fin (d i)) : (z i j : E) = a i j := by
    rw [show (z i j : E) = e xE i j j from hf x i j j, hxe]
    exact diagonal_apply_eq _ _
  have hzInj (i : Fin m) : Function.Injective (z i) := by
    intro j k hjk
    exact ha i ((hz i j).symm.trans ((congrArg Subtype.val hjk).trans (hz i k)))
  have hzx : f xL = fun i => diagonal (z i) := by
    funext i
    apply Matrix.ext
    intro j k
    by_cases hjk : j = k
    · subst k
      exact (diagonal_apply_eq _ _).symm
    · rw [diagonal_apply_ne _ hjk]
      apply Subtype.val_injective
      rw [show ((f xL i j k : L) : E) = e xE i j k from hf x i j k, hxe]
      exact diagonal_apply_ne _ hjk
  have : IsSemisimpleRing T := Langlands.Algebra.semisimpleScalarExtension F L A inferInstance
    (Or.inl inferInstance)
  have hxL : xL ∈ regularSet L T := (regularScalarExtension F L A).2 x |>.mpr hx
  refine ⟨m, d, L₀, f, fun y hy hxy => ?_⟩
  let yL : T := (1 : L) ⊗ₜ[F] y
  have hyL : yL ∈ regularSet L T := (regularScalarExtension F L A).2 y |>.mpr hy
  have hComm : xL * yL = yL * xL := by
    let incl : A →ₐ[F] T := includeRight
    change incl x * incl y = incl y * incl x
    simpa only [map_mul] using congrArg incl hxy.eq
  have hCyx : Subalgebra.centralizer L ({yL} : Set T) =
      Subalgebra.centralizer L ({xL} : Set T) :=
    centralizer_eq_of_commuting_regular hyL hxL hComm.symm
  let w (i : Fin m) := diag (f yL i)
  have hw (i : Fin m) : f yL i = diagonal (w i) := by
    apply matrix_eq_diagonal_of_commute_diagonal (z i) (hzInj i)
    have hp := congrArg (fun p : T => f p i) hComm.symm
    simpa only [map_mul, Pi.mul_apply, hzx] using hp
  refine ⟨w, ?_, funext hw⟩
  intro i j k heq
  by_contra hjk
  let N : SplitMatrixProduct L d := Pi.single i (single j k (1 : L))
  have hNy : N * f yL = f yL * N := by
    funext l
    change N l * f yL l = f yL l * N l
    by_cases hli : l = i
    · subst l
      rw [show N i = single j k (1 : L) from Pi.single_eq_same _ _, hw i]
      exact mul_single_eq_single_mul_of_eigenvalue_eq (w i) heq
    · rw [show N l = 0 from Pi.single_eq_of_ne hli _, zero_mul, mul_zero]
  have hmY : f.symm N ∈ Subalgebra.centralizer L ({yL} : Set T) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    apply f.injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hNy.symm
  have hmX : f.symm N ∈ Subalgebra.centralizer L ({xL} : Set T) := hCyx ▸ hmY
  have hm : xL * f.symm N = f.symm N * xL := by
    rw [Subalgebra.mem_centralizer_iff] at hmX
    exact hmX xL (Set.mem_singleton _)
  have hNx : f xL * N = N * f xL := by
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using congrArg f hm
  have hEntry := congrArg (fun p : SplitMatrixProduct L d => p i j k) hNx
  change ((f xL i) * N i) j k = (N i * f xL i) j k at hEntry
  rw [hzx, show N i = single j k (1 : L) from Pi.single_eq_same _ _] at hEntry
  change (diagonal (z i) * single j k (1 : L)) j k =
    (single j k (1 : L) * diagonal (z i)) j k at hEntry
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply_same, mul_one, one_mul] at hEntry
  exact hjk (hzInj i hEntry)

end Langlands.HarmonicAnalysis.UnitConjugation
