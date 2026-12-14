import Langlands.BaseChange.Unitary.SimilitudeCentralizerRegular
import Langlands.GroupScheme.Trigonalizable.FiniteEtaleEvaluation
import Langlands.Shimura.Unitary.KottwitzSplitChartExtension

/-! # Matrix regularity in a chart over an étale center -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

open Langlands.GroupScheme.EtaleExtensionSplit Langlands.Shimura.KottwitzLocal
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

variable {F K A B : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
  [CommRing A] [Algebra F A] [Algebra.Etale F A] [Ring B] [Algebra F B] {n : ℕ}

/-- The geometric matrix chart indexed by evaluations of the étale center. -/
def similitudeEtaleMatrixChart (K : Type) [Field K] [Algebra F K] [IsAlgClosed K]
    (q : B ≃ₐ[F] Matrix (Fin n) (Fin n) A) :
    K ⊗[F] B ≃+* ((A →ₐ[F] K) → Matrix (Fin n) (Fin n) K) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[F] K) q).toRingEquiv.trans
    ((tensorMatrixEquiv (m := Fin n) F A K).toRingEquiv.trans
      ((evaluationEquiv F K A).toRingEquiv.mapMatrix.trans Matrix.piRingEquiv))

theorem similitudeEtaleMatrixChart_apply (q : B ≃ₐ[F] Matrix (Fin n) (Fin n) A)
    (x : B) (a : A →ₐ[F] K) : similitudeEtaleMatrixChart K q (1 ⊗ₜ[F] x) a =
      (q x).map a := by
  ext i j
  change evaluationEquiv F K A (tensorMatrixEquiv F A K ((1 : K) ⊗ₜ[F] q x) i j) a =
    a (q x i j)
  rw [tensorMatrixEquiv_tmul, evaluationEquiv_tmul, one_mul]

omit [IsAlgClosed K] in
private theorem factor_reduced {I R : Type} [Ring R]
    (e : R ≃+* (I → Matrix (Fin n) (Fin n) K)) (x : R)
    (h : ∀ y : R, Commute x y → y * y = 0 → y = 0) (i : I) :
    SimilitudeReducedCommutant (e x i) := by
  classical
  intro N hN hN2
  let v : I → Matrix (Fin n) (Fin n) K := fun j => if j = i then N else 0
  have hc : Commute x (e.symm v) := by
    apply e.injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply]
    funext j
    by_cases hj : j = i
    · subst j
      simpa [v] using hN.eq
    · simp [v, hj]
  have hz : e.symm v * e.symm v = 0 := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero]
    funext j
    by_cases hj : j = i <;> simp [v, hj, hN2]
  have hv := congrArg e (h _ hc hz)
  rw [RingEquiv.apply_symm_apply, map_zero] at hv
  simpa [v] using congrFun hv i

/-- Detect separability in every field specialization by testing the geometric
commutant for square-zero elements. -/
theorem similitude_separable_of_etale_chart (q : B ≃ₐ[F] Matrix (Fin n) (Fin n) A)
    (x : B) (h : ∀ (K : Type) [Field K] [Algebra F K] [IsAlgClosed K],
      ∀ y : K ⊗[F] B, Commute ((1 : K) ⊗ₜ[F] x) y → y * y = 0 → y = 0)
    {L : Type} [Field L] (a : A →+* L) : ((q x).map a).charpoly.Separable := by
  let K := AlgebraicClosure L
  let f := (algebraMap L K).comp a
  let : Algebra F K := (f.comp (algebraMap F A)).toAlgebra
  let g : A →ₐ[F] K := { f with commutes' := fun _ => rfl }
  have hc := factor_reduced (similitudeEtaleMatrixChart K q) ((1 : K) ⊗ₜ[F] x) (h K) g
  rw [similitudeEtaleMatrixChart_apply] at hc
  apply (Polynomial.separable_map (algebraMap L K)).mp
  rw [← Matrix.charpoly_map]
  exact similitude_charpoly_separable_of_no_square_zero _ hc

end Langlands.BaseChange.Unitary
