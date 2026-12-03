import Langlands.Group.GL.Transvection
import Langlands.Shimura.Coefficients.AlgebraicIrreducibilityExtension
import Langlands.Shimura.Coefficients.SimilitudeUnipotentCurves
import Langlands.Shimura.PEL.HarrisTaylorCMAlgebraicDifferential
import Langlands.Shimura.Unitary.HarrisDistinguishedLieFactor

/-! # The distinguished matrix factor of the complex Harris coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField AlgebraInvolution _root_.Algebra
open LieAlgebra.SpecialLinear (sl)
open scoped TensorProduct Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Places" => (E →+* ℝ)
local notation "place" => C.distinguished
local notation "G" => D.rationalInvolution
local notation "Gcoeff" => AlgebraInvolution.baseChange G K
local notation "basisE" => D.totallyRealBasis
local notation "Mat" S:max => Matrix (Fin n) (Fin n) S
local notation "Gprod" S:max => ((Places → (Mat S)ˣ) × Sˣ)
local notation "Alg" S:max => (S ⊗[K] (K ⊗[ℚ] A))

section Split

variable (S : Type) [CommRing S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
  [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra K S]

/-- The coefficient-field matrix chart over a complex test algebra. -/
def cmHarrisCoefficientMatrixChart : Alg S ≃ₐ[S] (Places → Mat S × Mat S) :=
  (baseChangeTowerEquiv ℚ K S A).symm.trans (C.scalarMatrixEquiv basisE S)

/-- The coefficient-field point group over a complex test algebra in product coordinates. -/
def cmHarrisCoefficientGroupChart : (Gcoeff).Points S ≃* Gprod S :=
  (baseChangeTowerSimilitudes K S (G)).symm.trans (C.scalarGroupSplitting basisE S)

@[simp] theorem cmHarrisCoefficientGroupChart_matrix (g : (Gcoeff).Points S) (j : Places) :
    ((cmHarrisCoefficientGroupChart (K := K) D C S g).1 j : Mat S) =
      (cmHarrisCoefficientMatrixChart (K := K) D C S (g.val.1 : Alg S) j).1 := rfl

@[simp] theorem cmHarrisCoefficientGroupChart_multiplier (g : (Gcoeff).Points S) :
    (cmHarrisCoefficientGroupChart (K := K) D C S g).2 = Points.multiplier (Gcoeff) S g := by
  apply Units.ext
  rfl

/-- Include the distinguished general linear group into the split product, with multiplier one. -/
def cmHarrisProductFactor : (Mat S)ˣ →* Gprod S where
  toFun g := (fun j => if j = place then g else 1, 1)
  map_one' := by
    apply Prod.ext
    · funext j
      change (if j = place then (1 : (Mat S)ˣ) else 1) = 1
      simp
    · rfl
  map_mul' g h := by
    apply Prod.ext
    · funext j
      by_cases hj : j = place <;> simp [hj]
    · exact (one_mul 1).symm

/-- The distinguished factor of the actual coefficient-field point group. -/
def cmHarrisCoefficientPointFactor : (Mat S)ˣ →* (Gcoeff).Points S :=
  (cmHarrisCoefficientGroupChart (K := K) D C S).symm.toMonoidHom.comp (cmHarrisProductFactor D C S)

/-- The support inclusion for the first matrix at the distinguished place. -/
def cmHarrisCoefficientSupportedMatrix : Mat S →ₗ[S] Alg S :=
  (cmHarrisCoefficientMatrixChart (K := K) D C S).symm.toLinearMap.comp
    ((LinearMap.single S (fun _ : Places => Mat S × Mat S) place).comp (LinearMap.inl S (Mat S) (Mat S)))

@[simp] theorem cmHarrisCoefficientMatrixChart_supported (M : Mat S) :
    cmHarrisCoefficientMatrixChart (K := K) D C S (cmHarrisCoefficientSupportedMatrix (K := K) D C S M) =
      Pi.single place (M, 0) := (cmHarrisCoefficientMatrixChart (K := K) D C S).apply_symm_apply _

/-- At multiplier differential zero, the tangent of the point factor is the supported matrix
minus its involution image. -/
def cmHarrisCoefficientTangent : Mat S →ₗ[S] Alg S :=
  cmHarrisCoefficientSupportedMatrix (K := K) D C S -
    ((Gcoeff).baseChange S).linear.comp (cmHarrisCoefficientSupportedMatrix (K := K) D C S)

@[simp] theorem cmHarrisCoefficientTangent_apply (M : Mat S) :
    cmHarrisCoefficientTangent (K := K) D C S M =
      cmHarrisCoefficientSupportedMatrix (K := K) D C S M -
        ((Gcoeff).baseChange S) (cmHarrisCoefficientSupportedMatrix (K := K) D C S M) := rfl

/-- The coefficient-field chart respects the Harris signature involution. -/
theorem cmHarrisCoefficientMatrixChart_involution (X : Alg S) :
    cmHarrisCoefficientMatrixChart (K := K) D C S (((Gcoeff).baseChange S) X) =
      harrisScalarMatrixInvolution S n Places place (cmHarrisCoefficientMatrixChart (K := K) D C S X) := by
  let e := baseChangeTowerEquiv ℚ K S A
  have h : e.symm (((Gcoeff).baseChange S) X) = (G).baseChange S (e.symm X) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans
      ((baseChangeTowerEquiv_involution K S (G) (e.symm X)).trans
        (congrArg ((Gcoeff).baseChange S) (e.apply_symm_apply X))).symm
  change C.scalarMatrixEquiv basisE S (e.symm (((Gcoeff).baseChange S) X)) =
    harrisScalarMatrixInvolution S n Places place (C.scalarMatrixEquiv basisE S (e.symm X))
  rw [h]
  exact C.scalarMatrixEquiv_involution S basisE (e.symm X)

set_option maxHeartbeats 600000 in
private theorem cmHarrisCoefficientMatrixChart_involution_supported (M : Mat S) (q : Places) :
    cmHarrisCoefficientMatrixChart (K := K) D C S
      (((Gcoeff).baseChange S) (cmHarrisCoefficientSupportedMatrix (K := K) D C S M)) q =
      if q = place then (0, ComplexMatrix.signatureTransposeOver S n (n - 1) M) else (0, 0) := by
  rw [cmHarrisCoefficientMatrixChart_involution, cmHarrisCoefficientMatrixChart_supported]
  change ComplexMatrix.scalarSignatureInvolution S n (if q = place then n - 1 else n)
      ((Pi.single place (M, 0) : Places → Mat S × Mat S) q) = _
  rw [ComplexMatrix.scalarSignatureInvolution_apply]
  by_cases h : q = place
  · subst q
    simp [ComplexMatrix.signatureTransposeOver]
  · simp [h, ComplexMatrix.signatureTransposeOver]

@[simp] theorem cmHarrisCoefficientMatrixChart_tangent_first (M : Mat S) (q : Places) :
    (cmHarrisCoefficientMatrixChart (K := K) D C S (cmHarrisCoefficientTangent (K := K) D C S M) q).1 =
      (Pi.single place M : Places → Mat S) q := by
  rw [cmHarrisCoefficientTangent_apply, map_sub, cmHarrisCoefficientMatrixChart_supported]
  change (((Pi.single place (M, 0) : Places → Mat S × Mat S) q) - cmHarrisCoefficientMatrixChart (K := K) D C S
    (((Gcoeff).baseChange S) (cmHarrisCoefficientSupportedMatrix (K := K) D C S M)) q).1 = _
  rw [cmHarrisCoefficientMatrixChart_involution_supported]
  by_cases h : q = place <;> simp [h]

/-- The tangent lies in the infinitesimal multiplier-one group. -/
theorem cmHarrisCoefficientTangent_anti (M : Mat S) :
    ((Gcoeff).baseChange S) (cmHarrisCoefficientTangent (K := K) D C S M) =
      -cmHarrisCoefficientTangent (K := K) D C S M := by
  rw [cmHarrisCoefficientTangent_apply, ((Gcoeff).baseChange S).apply_sub',
    ((Gcoeff).baseChange S).apply_apply, neg_sub]

/-- The multiplier equation of the distinguished matrix tangent. -/
theorem cmHarrisCoefficientTangent_eqn (M : Mat S) :
    cmHarrisCoefficientTangent (K := K) D C S M +
      (Gcoeff).baseChange S (cmHarrisCoefficientTangent (K := K) D C S M) =
        algebraMap S (Alg S) 0 := by
  rw [cmHarrisCoefficientTangent_anti, add_neg_cancel, map_zero]

/-- The image of a square-zero matrix unit gives a square-zero similitude tangent. -/
theorem cmHarrisCoefficientTangent_sq_zero (M : Mat S) (hM : M * M = 0) :
    cmHarrisCoefficientTangent (K := K) D C S M * cmHarrisCoefficientTangent (K := K) D C S M = 0 := by
  let X := cmHarrisCoefficientSupportedMatrix (K := K) D C S M
  let τ := (Gcoeff).baseChange S
  let e := cmHarrisCoefficientMatrixChart (K := K) D C S
  have heX : e X = Pi.single place (M, 0) := cmHarrisCoefficientMatrixChart_supported D C S M
  have heτ (q : Places) : e (τ X) q = if q = place then
      (0, ComplexMatrix.signatureTransposeOver S n (n - 1) M) else (0, 0) :=
    cmHarrisCoefficientMatrixChart_involution_supported D C S M q
  have hx : X * X = 0 := by
    apply e.injective
    rw [_root_.map_mul, map_zero]
    rw [heX, ← Pi.single_mul]
    simp [hM]
  have hτ : τ X * τ X = 0 := by rw [← τ.apply_mul, hx, τ.apply_zero]
  have hcross : X * τ X = 0 ∧ τ X * X = 0 := by
    constructor <;> apply e.injective <;> rw [_root_.map_mul, map_zero] <;> funext q
    · change e X q * e (τ X) q = 0
      rw [heτ, heX]
      by_cases hq : q = place <;> simp [hq]
    · change e (τ X) q * e X q = 0
      rw [heτ, heX]
      by_cases hq : q = place <;> simp [hq]
  change (X - τ X) * (X - τ X) = 0
  simp only [sub_mul, mul_sub, hx, hτ, hcross.1, hcross.2, sub_zero]

end Split

section Transvection

variable (S : Type) [Field S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
  [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra K S]

/-- The distinguished point factor sends a transvection to the additive curve of its
square-zero tangent. -/
theorem cmHarrisCoefficientPointFactor_transvection
    (i j : Fin n) (hij : i ≠ j) (s : S) :
    cmHarrisCoefficientPointFactor (K := K) D C S (Langlands.GeneralLinear.transvectionUnit i j hij s) =
      (Gcoeff).squareZeroPoint (cmHarrisCoefficientTangent (K := K) D C S (Matrix.single i j 1))
        (cmHarrisCoefficientTangent_anti D C S _) (cmHarrisCoefficientTangent_sq_zero D C S _
          (Matrix.single_mul_single_of_ne (1 : S) i j i hij.symm 1)) s := by
  let X := cmHarrisCoefficientTangent (K := K) D C S (Matrix.single i j 1)
  let hX := cmHarrisCoefficientTangent_anti (K := K) D C S (Matrix.single i j 1)
  let hXX := cmHarrisCoefficientTangent_sq_zero (K := K) D C S (Matrix.single i j 1)
    (Matrix.single_mul_single_of_ne (1 : S) i j i hij.symm 1)
  let e := cmHarrisCoefficientGroupChart (K := K) D C S
  apply e.injective
  change e (e.symm (cmHarrisProductFactor D C S (Langlands.GeneralLinear.transvectionUnit i j hij s))) =
    e ((Gcoeff).squareZeroPoint X hX hXX s)
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext q
    apply Units.ext
    rw [cmHarrisCoefficientGroupChart_matrix, squareZeroPoint_val, map_add, _root_.map_one, map_smul]
    change (↑(if q = place then Langlands.GeneralLinear.transvectionUnit i j hij s else 1) : Mat S) =
      1 + s • (cmHarrisCoefficientMatrixChart (K := K) D C S X q).1
    rw [cmHarrisCoefficientMatrixChart_tangent_first]
    by_cases hq : q = place
    · simp [hq, Langlands.GeneralLinear.transvectionUnit, Matrix.transvection, Matrix.smul_single]
    · simp [hq]
  · apply Units.ext
    rfl

end Transvection

section Complex

variable [Algebra K ℂ]

omit [NumberField E] [IsScalarTower E F A] [IsScalarTower ℚ E A] in
include D in
private theorem injective_harrisComplexAlgebraMap : Function.Injective (algebraMap ℂ (ℂ ⊗[ℚ] A)) := by
  have : IsSimpleRing A := D.simple
  exact Algebra.TensorProduct.includeLeft_injective (S := ℂ) (algebraMap ℚ A).injective

/-- On the distinguished special linear factor the real differential is the algebraic
first-order action of its paired matrix tangent. -/
theorem cmHarrisDifferential_distinguished_apply
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W))
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ) (Y : sl (Fin n) ℂ) :
    σ (harrisDistinguishedLie place Y) =
      ρ.tangentDifferential (cmHarrisCoefficientTangent (K := K) D C ℂ Y.val) 0
        (cmHarrisCoefficientTangent_eqn D C ℂ Y.val) := by
  let e := C.harrisComplexLieEquiv basisE (injective_harrisComplexAlgebraMap D)
  let X := e.symm (harrisDistinguishedLie place Y)
  let τ := (Gcoeff).baseChange ℂ
  let V := towerLie (G) K ℂ X
  let Z := cmHarrisCoefficientTangent (K := K) D C ℂ Y.val
  have he : e X = harrisDistinguishedLie place Y := e.apply_symm_apply _
  have hfactor : (e X).factor = 0 := congrArg HarrisLieAlgebra.factor he
  have hfirst (j : Places) : (C.scalarMatrixEquiv basisE ℂ X.val j).1 = (Pi.single place Y.val : Places → Mat ℂ) j := by
    exact (C.harrisComplexLieEquiv_matrices basisE (injective_harrisComplexAlgebraMap D) X j).symm.trans
      ((congrArg (fun x : HarrisLieAlgebra n Places => x.matrices j) he).trans
        (congrFun (harrisDistinguishedLie_matrices place Y) j))
  have hV : V.val = Z := by
    let e' := cmHarrisCoefficientMatrixChart (K := K) D C ℂ
    apply e'.injective
    have hv (j : Places) : e' V.val j = C.scalarMatrixEquiv basisE ℂ X.val j := by
      change C.scalarMatrixEquiv basisE ℂ ((baseChangeTowerEquiv ℚ K ℂ A).symm (towerMap K ℂ X.val)) j = _
      rw [← baseChangeTowerEquiv_toAlgHom_eq_towerMap]
      exact congrArg (fun u => C.scalarMatrixEquiv basisE ℂ u j)
        ((baseChangeTowerEquiv ℚ K ℂ A).symm_apply_apply X.val)
    have hZ : Z + τ Z = algebraMap ℂ (Alg ℂ) 0 := by
      rw [cmHarrisCoefficientTangent_anti, add_neg_cancel, map_zero]
    have hX : X.val + (G).baseChange ℂ X.val = algebraMap ℂ (ℂ ⊗[ℚ] A) 0 := by
      have h := ((G).baseChange ℂ).add_apply_eq_lieMultiplier (injective_harrisComplexAlgebraMap D) X
      exact h.trans (congrArg (algebraMap ℂ (ℂ ⊗[ℚ] A)) hfactor)
    have hVeq : V.val + τ V.val = algebraMap ℂ (Alg ℂ) 0 := by
      change towerMap K ℂ X.val + τ (towerMap K ℂ X.val) = _
      rw [← towerMap_involution, ← map_add, hX, towerMap_scalar]
    have hsecond (U : Alg ℂ) (hU : U + τ U = algebraMap ℂ (Alg ℂ) 0) (j : Places) :
        (e' U j).2 = -ComplexMatrix.signatureTransposeOver ℂ n (if j = place then n - 1 else n) (e' U j).1 := by
      have hs : (e' U j).2 + (e' (τ U) j).2 = 0 := by
        have H := congrArg (fun u : Alg ℂ => (e' u j).2) hU
        simpa only [_root_.map_add, _root_.map_zero, Pi.add_apply, Pi.zero_apply,
          Prod.snd_add, Prod.snd_zero] using H
      have hi : (e' (τ U) j).2 =
          ComplexMatrix.signatureTransposeOver ℂ n (if j = place then n - 1 else n) (e' U j).1 := by
        change (cmHarrisCoefficientMatrixChart (K := K) D C ℂ (((Gcoeff).baseChange ℂ) U) j).2 = _
        rw [cmHarrisCoefficientMatrixChart_involution]
        exact congrArg Prod.snd
          (ComplexMatrix.scalarSignatureInvolution_apply ℂ n (if j = place then n - 1 else n) (e' U j))
      rw [hi] at hs
      exact eq_neg_of_add_eq_zero_left hs
    funext j
    have h₁ : (e' V.val j).1 = (e' Z j).1 := by
      rw [hv, hfirst]
      exact (cmHarrisCoefficientMatrixChart_tangent_first D C ℂ Y.val j).symm
    exact Prod.ext h₁ ((hsecond V.val hVeq j).trans (by rw [h₁, hsecond Z hZ j]))
  have hzero : τ.lieMultiplier (D.injective_algebraMap_complex K) V = 0 := by
    apply τ.lieMultiplier_eq
    rw [hV, cmHarrisCoefficientTangent_anti, add_neg_cancel, map_zero]
  exact (DFunLike.congr_fun (eq_cmHarrisAlgebraicDifferential D C ρ σ hσ)
    (harrisDistinguishedLie place Y)).trans (by
      change ρ.differential ℂ (D.injective_algebraMap_complex K) V = _
      rw [ρ.differential_apply]
      exact ρ.tangentDifferential_congr _ _ hV hzero)

end Complex

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
