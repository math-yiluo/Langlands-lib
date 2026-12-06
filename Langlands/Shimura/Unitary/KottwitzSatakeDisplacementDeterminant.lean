import Langlands.Shimura.Unitary.KottwitzSatakeDisplacementHaar
import Langlands.Shimura.Unitary.KottwitzSatakeSkewBaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # The regular torus displacement determinant -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable (C : GeometricChart c θ)

/-- Row and column indices for a strictly upper triangular entry. -/
abbrev StrictUpperPosition (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

local notation "L" => PadicAlgCl p
local notation "eL" => AlgHom.id ℚ L
local notation "Vgeom" => upperSkewTensor C eL
local notation "J" => (E →+* ℝ) × StrictUpperPosition n
local notation "ε" => cmFactorEmbeddingEquiv Φ hΦ

omit [IsScalarTower E K A] in
private theorem coordinatesOver_identity (x : L ⊗[ℚ] A) :
    C.coordinatesOver eL x = C.coordinates x := by
  change C.coordinates (AlgebraInvolution.changeCoefficients eL x) = _
  rw [AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]

private theorem geometricCoordinates_involution (hn : 0 < n) (x : L ⊗[ℚ] A)
    (i : K →+* ℂ) (k l : Fin n) :
    C.coordinates (σ.rationalInvolution.baseChange L x) i k l =
      C.coordinates x (ComplexEmbedding.conjugate i) l.rev k.rev := by
  simpa only [coordinatesOver_identity C] using C.coordinatesOver_involution eL hn x i k l

private theorem mem_geometricUpperSkew_iff (hn : 0 < n) {x : L ⊗[ℚ] A} :
    x ∈ Vgeom ↔
      (∀ i (k l : Fin n), ¬ k < l → C.coordinates x i k l = 0) ∧
      (∀ i k l, C.coordinates x (ComplexEmbedding.conjugate i) l.rev k.rev =
        -C.coordinates x i k l) := by
  rw [mem_upperSkewTensor_iff]
  constructor
  · rintro ⟨hupper, hskew⟩
    refine ⟨fun i k l h => ?_, fun i k l => ?_⟩
    · rw [← coordinatesOver_identity C]
      exact hupper i k l (Nat.lt_succ_iff.mpr (le_of_not_gt h))
    · rw [← geometricCoordinates_involution C hn, hskew, map_neg, Pi.neg_apply, Matrix.neg_apply]
  · rintro ⟨hupper, hskew⟩
    refine ⟨?_, ?_⟩
    · intro i k l h
      rw [coordinatesOver_identity C]
      exact hupper i k l (not_lt_of_ge (Nat.lt_succ_iff.mp h))
    · apply C.coordinates.injective
      funext i
      ext k l
      rw [geometricCoordinates_involution C hn, map_neg, Pi.neg_apply, Matrix.neg_apply]
      exact hskew i k l

private theorem conjugate_cmFactorEmbedding (τ : E →+* ℝ) (b : Bool) :
    ComplexEmbedding.conjugate (ε (τ, b)) = ε (τ, !b) :=
  (cmFactorEmbeddingEquiv_cmSwap hΦ (τ, b)).symm

/-- The strict upper entries in one factor of each CM pair are free coordinates
on the geometric skew space. -/
def upperSkewGeometricCoordinates (hn : 0 < n) : Vgeom ≃ₗ[L] (J → L) := by
  let entries : Vgeom →ₗ[L] (J → L) :=
    { toFun := fun x j => C.coordinates x (ε (j.1, true)) j.2.1.1 j.2.1.2
      map_add' := by intro x y; funext j; simp
      map_smul' := by intro a x; funext j; simp }
  refine LinearEquiv.ofBijective entries ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hx'⟩ := (mem_geometricUpperSkew_iff C hn).mp x.2
    obtain ⟨hy, hy'⟩ := (mem_geometricUpperSkew_iff C hn).mp y.2
    apply Subtype.ext
    apply C.coordinates.injective
    funext i
    ext k l
    obtain ⟨⟨τ, b⟩, rfl⟩ := (ε).surjective i
    by_cases h : k < l
    · cases b
      · have hx'' := hx' (ε (τ, true)) l.rev k.rev
        have hy'' := hy' (ε (τ, true)) l.rev k.rev
        simp only [conjugate_cmFactorEmbedding hΦ, Bool.not_true, Fin.rev_rev] at hx'' hy''
        rw [hx'', hy'']
        exact congrArg Neg.neg (congrFun hxy (τ, ⟨(l.rev, k.rev), Fin.rev_lt_rev.mpr h⟩))
      · exact congrFun hxy (τ, ⟨(k, l), h⟩)
    · rw [hx _ _ _ h, hy _ _ _ h]
  · intro z
    let M₀ (τ : E →+* ℝ) : Matrix (Fin n) (Fin n) L :=
      fun k l => if h : k < l then z (τ, ⟨(k, l), h⟩) else 0
    let M (i : K →+* ℂ) : Matrix (Fin n) (Fin n) L := fun k l =>
      let j := (ε).symm i
      if j.2 then M₀ j.1 k l else -M₀ j.1 l.rev k.rev
    have hM (τ : E →+* ℝ) (b : Bool) (k l : Fin n) :
        M (ε (τ, b)) k l = if b then M₀ τ k l else -M₀ τ l.rev k.rev := by
      simp only [M, Equiv.symm_apply_apply]
    let x := C.coordinates.symm M
    have hx : C.coordinates x = M := C.coordinates.apply_symm_apply M
    have hxmem : x ∈ Vgeom := by
      apply (mem_geometricUpperSkew_iff C hn).mpr
      rw [hx]
      constructor
      · intro i k l h
        obtain ⟨⟨τ, b⟩, rfl⟩ := (ε).surjective i
        cases b
        · have hr : ¬ l.rev < k.rev := fun hr => h (Fin.rev_lt_rev.mp hr)
          simp only [hM, Bool.false_eq_true, ite_false, M₀, dite_eq_right hr, neg_zero]
        · simp only [hM, ite_true, M₀, dite_eq_right h]
      · intro i k l
        obtain ⟨⟨τ, b⟩, rfl⟩ := (ε).surjective i
        rw [conjugate_cmFactorEmbedding hΦ]
        cases b <;>
          simp only [Bool.not_false, Bool.not_true, hM, Bool.false_eq_true, ite_false,
            ite_true, Fin.rev_rev, neg_neg]
    refine ⟨⟨x, hxmem⟩, ?_⟩
    funext j
    change C.coordinates x (ε (j.1, true)) j.2.1.1 j.2.1.2 = z j
    rw [hx, hM, ite_eq_left rfl]
    exact dite_eq_left j.2.2

theorem upperSkewGeometricCoordinates_apply (hn : 0 < n) (x : Vgeom) (j : J) :
    upperSkewGeometricCoordinates hΦ C hn x j =
      C.coordinates x (ε (j.1, true)) j.2.1.1 j.2.1.2 := rfl

variable {S : Type uS} [Field S] [Algebra ℚ S] [Module.Finite ℚ A]
variable (e : S →ₐ[ℚ] PadicAlgCl p) (f : BaseField p →ₐ[ℚ] S)

local notation "V" => upperSkewTensor C e
local notation "G" => σ.rationalInvolution.Points S

/-- Over the geometric field the displacement is diagonal in the strict upper
coordinates of the selected CM factors. -/
theorem embedding_det_upperSkewDisplacement [CharZero S] (he : e.comp f = baseEmbedding p)
    (hn : 0 < n) (t : G)
    (a : (K →+* ℂ) → Fin n → L) (ha : ∀ i, pointMatrices C e t i = Matrix.diagonal (a i)) :
    e (LinearMap.det (upperSkewDisplacement C e t (fun i => ⟨a i, ha i⟩))) =
      ∏ j : J, (1 - a (ε (j.1, true)) j.2.1.2 / a (ε (j.1, true)) j.2.1.1) := by
  let : Algebra S L := e.toRingHom.toAlgebra
  let D := upperSkewDisplacement C e t (fun i => ⟨a i, ha i⟩)
  let Ψ := (upperSkewBaseChange f C e he hn).trans (upperSkewGeometricCoordinates hΦ C hn)
  let μ (j : J) := 1 - a (ε (j.1, true)) j.2.1.2 / a (ε (j.1, true)) j.2.1.1
  let diag := (Matrix.diagonal μ).toLin'
  have hΨ (l : L) (x : V) (j : J) :
      Ψ (l ⊗ₜ[S] x) j =
        l * C.coordinatesOver e x (ε (j.1, true)) j.2.1.1 j.2.1.2 := by
    rw [show Ψ (l ⊗ₜ[S] x) = upperSkewGeometricCoordinates hΦ C hn
        (upperSkewBaseChange f C e he hn (l ⊗ₜ[S] x)) from rfl,
      upperSkewGeometricCoordinates_apply, upperSkewBaseChange_tmul, map_smul,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hcomm : Ψ.toLinearMap.comp (D.baseChange L) = diag.comp Ψ.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro l x
    funext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      diag, Matrix.toLin'_apply, Matrix.mulVec_diagonal, hΨ]
    change l * C.coordinatesOver e (displacementTensor t x) (ε (j.1, true)) j.2.1.1 j.2.1.2 =
      μ j * (l * C.coordinatesOver e x (ε (j.1, true)) j.2.1.1 j.2.1.2)
    rw [coordinatesOver_displacementTensor C e (ha _), ← mul_left_comm]
  have hconj : Ψ.toLinearMap ∘ₗ (D.baseChange L) ∘ₗ Ψ.symm.toLinearMap = diag := by
    apply LinearMap.ext
    intro z
    change Ψ (D.baseChange L (Ψ.symm z)) = diag z
    exact (LinearMap.congr_fun hcomm (Ψ.symm z)).trans (congrArg diag (Ψ.apply_symm_apply z))
  calc
    e D.det = (D.baseChange L).det := (LinearMap.det_baseChange (A := L) D).symm
    _ = diag.det := by rw [← LinearMap.det_conj (D.baseChange L) Ψ, hconj]
    _ = _ := by rw [show diag = _ from rfl, LinearMap.det_toLin', Matrix.det_diagonal]

/-- The product of the skew superdiagonals gives the same displacement determinant
as the strict upper skew space. -/
theorem det_gradedUpperSkewDisplacementEquiv (he : e.comp f = baseEmbedding p)
    (hn : 0 < n) (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) :
    (↑(LinearEquiv.det (gradedUpperSkewDisplacementEquiv C e t ht)) : S) =
      LinearMap.det (upperSkewDisplacement C e t ht.diagonal) := by
  let grade := upperSkewGrading C e hn f he
  have hconj :
      (gradedUpperSkewDisplacementEquiv C e t ht).toLinearMap =
        grade.toLinearMap ∘ₗ upperSkewDisplacement C e t ht.diagonal ∘ₗ grade.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext d
    change upperSkewDegreeDisplacement C e t ht.diagonal d (x d) =
      grade (upperSkewDisplacement C e t ht.diagonal (grade.symm x)) d
    rw [upperSkewGrading_displacement, LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.coe_det, hconj, LinearMap.det_conj]

end Langlands.Shimura.KottwitzLocal
