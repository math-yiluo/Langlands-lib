import Langlands.Shimura.PEL.HarrisRegularFrameUnits
import Langlands.Shimura.PEL.RegularFormScalarChange
import Langlands.AbelianScheme.ComplexNormalizedRegularForm
import Langlands.AbelianScheme.Tate.ComplexAdelicWeil
import Langlands.AbelianScheme.Tate.WeilFrame

/-! # Units of Weil frames of regular complex period modules -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Global Langlands.Shimura.PEL Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.GroupScheme

local notation "Af" => FiniteAdeles ℚ
local notation "P" => (fun _ : ℕ => True)

section Frames

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)
  (h : RationalProfiniteIntegerAdeleComparison)

set_option quotPrecheck false in
local notation "QH" => (ℚ ⊗[ℤ] (u.obj X).periodLattice)

/-- The finite-adelic Tate frame obtained by extending a rational regular
period frame to the finite adeles and applying the actual finite-adelic
period comparison. -/
def adelicRegularPeriodFrame (f : u.RegularPeriodFrame i) :
    letI := scalarExtensionAlgebraModule D D Af
    Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase) := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  exact (scalarExtensionLinearEquiv Af f).trans (u.adelicPeriodModuleEquiv i h)

theorem adelicRegularPeriodFrame_apply (f : u.RegularPeriodFrame i) (x : Af ⊗[ℚ] D) :
    letI := u.periodModule i
    letI := u.periodModule_isScalarTower i
    u.adelicRegularPeriodFrame i h f x =
      (u.obj X).adelicRationalPeriodEquiv h
        (LinearEquiv.baseChange ℚ Af D QH (f.restrictScalars ℚ) x) :=
  rfl

/-- The unit of the finite-adelic regular algebra comparing an actual
Tate frame with the frame of a rational regular period frame. -/
def periodFrameUnit (f : u.RegularPeriodFrame i)
    (η : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase)) : (Af ⊗[ℚ] D)ˣ := by
  letI := scalarExtensionAlgebraModule D D Af
  exact regularOperatorUnit (η.trans (u.adelicRegularPeriodFrame i h f).symm)

/-- An actual Tate frame is the rational period frame after right
multiplication by its frame unit. -/
theorem periodFrameUnit_spec (f : u.RegularPeriodFrame i)
    (η : letI := scalarExtensionAlgebraModule D D Af
      Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase)) (x : Af ⊗[ℚ] D) :
    η x = u.adelicRegularPeriodFrame i h f (x * (u.periodFrameUnit i h f η : Af ⊗[ℚ] D)) := by
  letI := scalarExtensionAlgebraModule D D Af
  have hx := regularOperatorUnit_apply (η.trans (u.adelicRegularPeriodFrame i h f).symm) x
  rw [LinearEquiv.trans_apply] at hx
  rw [periodFrameUnit, ← hx, LinearEquiv.apply_symm_apply]

/-- Scalar extension of the normalized regular form in terms of the
scalar-extended rational Riemann form. -/
theorem normalizedRegularForm_baseChange (f : u.RegularPeriodFrame i)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (R : Type) [CommRing R] [Algebra ℚ R] (x y : R ⊗[ℚ] D) :
    letI := u.periodModule i
    letI := u.periodModule_isScalarTower i
    (u.normalizedRegularForm i f Ω).baseChange R x y =
      -(((u.obj X).rationalRiemannForm Ω).baseChange R
        (LinearEquiv.baseChange ℚ R D QH (f.restrictScalars ℚ) x)
        (LinearEquiv.baseChange ℚ R D QH (f.restrictScalars ℚ) y)) := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, neg_add]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, neg_add]
    | tmul t b =>
      simp only [normalizedRegularForm, LinearMap.BilinForm.baseChange_tmul,
        LinearEquiv.baseChange_tmul, LinearMap.neg_apply, LinearMap.compl₁₂_apply,
        LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, neg_smul]

end Frames

section Weil

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  (hX : HasDualScheme X) (geometry : DualSchemeGeometry X hX)
  (MX : LineBundle ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (evaluation : tensorObj (poincareFamily X hX).obj.carrier MX.obj ≅
    structureSheaf ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)
  (h : RationalProfiniteIntegerAdeleComparison)

local notation "DX" => dualAbelianSchemeFromEvaluation X hX geometry preservation MX
  evaluation stability composition unitCoherence associativity comparison symmetry
local notation "finiteValue" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability X (u.obj X) hX geometry MX
  evaluation

/-- For every actual Weil-compatible Tate frame for a reference form `ψ`,
right multiplication by the frame unit carries the scalar extension of the
normalized period form to a unit multiple of the scalar extension of `ψ`. -/
theorem periodFrameUnit_normalizedForm (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : X ⟶ DX)
    (f : u.RegularPeriodFrame i) (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (ψ : LinearMap.BilinForm ℚ D)
    (η : Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
      symmetry stability hX geometry MX evaluation compatibility lam h i D ψ (𝟙 ComplexBase)) :
    ∃ c : Afˣ, ∀ x y : Af ⊗[ℚ] D,
      (u.normalizedRegularForm i f Ω).baseChange Af
          (x * (u.periodFrameUnit i h f η.1 : Af ⊗[ℚ] D))
          (y * (u.periodFrameUnit i h f η.1 : Af ⊗[ℚ] D)) =
        (c : Af) * ψ.baseChange Af x y := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  letI := TateTwist.Divisibility.finiteAdeleModule Γ(complexTest.left, ⊤) P h
  obtain ⟨t, ht⟩ := η.2
  let b := TateTwist.Divisibility.finiteAdeleBasisOf h
    (complexGeometricExponentialBasis ε hε)
  let g : Af ⊗[ℚ] D := u.periodFrameUnit i h f η.1
  let fAf := LinearEquiv.baseChange ℚ Af D (ℚ ⊗[ℤ] (u.obj X).periodLattice)
    (f.restrictScalars ℚ)
  refine ⟨-scalarEquivUnit (t.trans b.symm), fun x y => ?_⟩
  have hW := ht x y
  rw [u.periodFrameUnit_spec i h f η.1 x, u.periodFrameUnit_spec i h f η.1 y,
    adelicRegularPeriodFrame_apply, adelicRegularPeriodFrame_apply,
    adelicWeil_adelicRationalPeriodEquiv preservation composition unitCoherence associativity
      comparison symmetry stability compatibility (u.obj X) hX geometry MX evaluation h ε hε
      lam Ω.integralForm hB] at hW
  have hN := u.normalizedRegularForm_baseChange i f Ω Af (x * g) (y * g)
  change (u.normalizedRegularForm i f Ω).baseChange Af (x * g) (y * g) =
    -((Ω.integralForm.baseChange ℚ).baseChange Af (fAf (x * g)) (fAf (y * g))) at hN
  have hW' : (Ω.integralForm.baseChange ℚ).baseChange Af (fAf (x * g)) (fAf (y * g)) =
      b.symm (t (ψ.baseChange Af x y)) := by
    rw [← hW]
    exact (b.symm_apply_apply _).symm
  change (u.normalizedRegularForm i f Ω).baseChange Af (x * g) (y * g) = _
  rw [hN, hW', Units.val_neg, neg_mul]
  congr 1
  exact scalarEquiv_apply (t.trans b.symm) _

/-- If the normalized period form is the twist by `s` of the reference
form `ψ`, then right multiplication by the frame unit carries the scalar
extension of that twist to a unit multiple of the scalar extension of `ψ`. -/
theorem periodFrameUnit_form (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (lam : X ⟶ DX)
    (f : u.RegularPeriodFrame i) (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (ψ : LinearMap.BilinForm ℚ D) (s : Dˣ)
    (hs : u.normalizedRegularForm i f Ω = regularFormTwist ψ s)
    (η : Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
      symmetry stability hX geometry MX evaluation compatibility lam h i D ψ (𝟙 ComplexBase)) :
    ∃ c : Afˣ, ∀ x y : Af ⊗[ℚ] D,
      ψ.baseChange Af (x * (u.periodFrameUnit i h f η.1 : Af ⊗[ℚ] D) *
          (regularUnitDiagonal Af s : Af ⊗[ℚ] D))
        (y * (u.periodFrameUnit i h f η.1 : Af ⊗[ℚ] D)) =
        (c : Af) * ψ.baseChange Af x y := by
  obtain ⟨c, hc⟩ := u.periodFrameUnit_normalizedForm preservation composition unitCoherence
    associativity comparison symmetry stability compatibility hX geometry MX evaluation i h
    ε hε lam f Ω hB ψ η
  refine ⟨c, fun x y => ?_⟩
  rw [← hc, hs, regularFormTwist_baseChange]
  rfl

end Weil

end Langlands.AbelianScheme.ComplexExponentialSystem
