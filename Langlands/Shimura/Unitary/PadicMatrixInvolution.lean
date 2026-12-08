import Langlands.Shimura.Unitary.PadicMatrixCharts
import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm
import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# The rational involution in padic matrix charts
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (σ : SecondKindInvolution E K A)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)
local notation "bar" => placeConj (E := E) v

variable (φ : PlaceCharts K A (rationalPrimePlace p) n)

/-- The transported \(p\)-adic involution in the specified place-wise matrix charts. -/
def padicMatrixInvolution : AlgebraInvolution ℚ_[p] M :=
  (σ.rationalInvolution.baseChange ℚ_[p]).transport (padicMatrixChart φ)

theorem padicMatrixInvolution_apply_place (X : M) (w : FinitePlacesAbove K v) :
    padicMatrixInvolution σ φ X w =
      φ w (tensorConj σ w ((φ (bar w)).symm (X (bar w)))) := by
  obtain ⟨x, rfl⟩ := (padicMatrixChart φ).surjective X
  let a := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toAlgEquiv.toAlgHom
  let f : (ℚ_[p] ⊗[ℚ] A) →ₐ[ℚ] (adicCompletion ℚ v ⊗[ℚ] A) :=
    AlgebraInvolution.changeCoefficients a
  have h (z : ℚ_[p] ⊗[ℚ] A) (q : FinitePlacesAbove K v) :
      padicMatrixChart φ z q = φ q (PlaceTensor.placeTensorEquiv v A (f z) q) := rfl
  calc
    _ = φ w (PlaceTensor.placeTensorEquiv v A (f (σ.rationalInvolution.baseChange ℚ_[p] x)) w) :=
      congrArg (fun Z : M => Z w)
        ((σ.rationalInvolution.baseChange ℚ_[p]).transport_equiv (padicMatrixChart φ) x) |>.trans
          (h _ _)
    _ = φ w (PlaceTensor.placeTensorEquiv v A (σ.rationalInvolution.baseChange _ (f x)) w) :=
      congrArg (fun z => φ w (PlaceTensor.placeTensorEquiv v A z w))
        (σ.rationalInvolution.changeCoefficients_involution a x)
    _ = φ w (tensorConj σ w (PlaceTensor.placeTensorEquiv v A (f x) (bar w))) :=
      congrArg (φ w) (placeTensorEquiv_involution σ w (f x))
    _ = _ := by rw [h, AlgEquiv.symm_apply_apply]

theorem padicMatrixInvolution_coord (X Y : M) (w : FinitePlacesAbove K v)
    (h : X (bar w) = Y (bar w)) :
    padicMatrixInvolution σ φ X w = padicMatrixInvolution σ φ Y w := by
  rw [padicMatrixInvolution_apply_place, padicMatrixInvolution_apply_place, h]

omit [NumberField E] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] in
private theorem fixedTensorConj_involutive (w : FinitePlacesAbove K v) (hw : bar w = w) :
    Function.Involutive (tensorConjTo σ w w hw) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s b =>
    rw [tensorConjTo_tmul, tensorConjTo_tmul, fixedPlaceConj_involutive, σ.involution.apply_apply]

/-- The adjoint involution induced on a matrix factor fixed by conjugation. -/
def fixedMatrixInvolution (w : FinitePlacesAbove K v) (hw : bar w = w) :
    AlgebraInvolution ℚ (Mw w) where
  linear := ((φ w).toRingHom.toAddMonoidHom.comp
    ((tensorConjTo σ w w hw).toAddMonoidHom.comp (φ w).symm.toRingHom.toAddMonoidHom)).toRatLinearMap
  map_one := by
    change φ w (tensorConjTo σ w w hw ((φ w).symm 1)) = 1
    rw [map_one, tensorConjTo_one, map_one]
  map_mul X Y := by
    change φ w (tensorConjTo σ w w hw ((φ w).symm (X * Y))) =
      φ w (tensorConjTo σ w w hw ((φ w).symm Y)) * φ w (tensorConjTo σ w w hw ((φ w).symm X))
    rw [map_mul, tensorConjTo_mul, map_mul]
  involutive X := by
    change φ w (tensorConjTo σ w w hw ((φ w).symm
      (φ w (tensorConjTo σ w w hw ((φ w).symm X))))) = X
    rw [AlgEquiv.symm_apply_apply, fixedTensorConj_involutive, AlgEquiv.apply_symm_apply]

theorem padicMatrixInvolution_apply_fixed (X : M) (w : FinitePlacesAbove K v) (hw : bar w = w) :
    padicMatrixInvolution σ φ X w = fixedMatrixInvolution σ φ w hw (X w) := by
  rw [padicMatrixInvolution_apply_place]
  change φ w (tensorConj σ w ((φ (bar w)).symm (X (bar w)))) =
    φ w (tensorConjTo σ w w hw ((φ w).symm (X w)))
  exact congrArg (φ w) (tensorConjTo_apply_family σ w w hw fun q => (φ q).symm (X q)).symm

omit [NumberField E] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] in
theorem fixedMatrixInvolution_center (w : FinitePlacesAbove K v) (hw : bar w = w) (a : Lw w) :
    fixedMatrixInvolution σ φ w hw (algebraMap (Lw w) (Mw w) a) =
      algebraMap (Lw w) (Mw w) (completedConjTo w w hw a) := by
  change φ w (tensorConjTo σ w w hw ((φ w).symm (algebraMap (Lw w) (Mw w) a))) = _
  rw [AlgEquiv.commutes]
  change φ w (tensorConjTo σ w w hw (a ⊗ₜ[K] (1 : A))) = _
  rw [tensorConjTo_tmul, σ.involution.apply_one]
  exact (φ w).commutes _

end Langlands.Shimura.KottwitzUnramified.PadicCharts
