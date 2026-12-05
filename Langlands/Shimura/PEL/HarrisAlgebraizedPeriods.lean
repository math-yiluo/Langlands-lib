import Langlands.Shimura.PEL.HarrisHodgeAlgebraization
import Langlands.Shimura.PEL.ComplexHodgeLieComparison
import Mathlib.RingTheory.Flat.Basic

/-! # The rational and real periods of the algebraized Harris Hodge structure -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

namespace Langlands.Shimura.PEL.HarrisHodgeAlgebraization

open Langlands.AbelianScheme Langlands.Shimura.RegularHodge

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {u : ComplexExponentialSystem} {s : LocallyStandardRegularForm D.rationalInvolution}
  {H : HarrisRegularHodge D C s.unit} (P : HarrisHodgeAlgebraization D C u s H)

local notation "B" => (ℝ ⊗[ℚ] A)
set_option quotPrecheck false in
set_option quotPrecheck false in
local notation "QH" => (ℚ ⊗[ℤ] (u.obj P.X).periodLattice)
local notation "incl" => u.rationalPeriodInclusion P.X

private def rationalEquiv : A ≃ₗ[ℚ] QH := by
  let t := (P.lieEquiv.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ A 1)
  have ht : Function.Injective t := P.lieEquiv.injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective)
  exact (LinearEquiv.ofInjective t ht).trans
    ((LinearEquiv.ofEq _ _ P.periods_eq.symm).trans
      (LinearEquiv.ofInjective incl (u.rationalPeriodInclusion_injective P.X)).symm)

private theorem rationalEquiv_inclusion (a : A) :
    incl (P.rationalEquiv a) = P.lieEquiv ((1 : ℝ) ⊗ₜ[ℚ] a) := by
  let t := (P.lieEquiv.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ A 1)
  let e := LinearEquiv.ofInjective incl (u.rationalPeriodInclusion_injective P.X)
  have he := congrArg Subtype.val (e.apply_symm_apply
    (LinearEquiv.ofEq _ _ P.periods_eq.symm ⟨t a, LinearMap.mem_range_self t a⟩))
  exact he

/-- The actual rational period module of the algebraized object is the
rational regular left module. -/
def regularPeriodEquiv :
    letI := u.periodModule P.action
    A ≃ₗ[A] QH := by
  letI := u.periodModule P.action
  refine
    { (P.rationalEquiv).toEquiv with
      map_add' := (P.rationalEquiv).map_add
      map_smul' := fun a b => ?_ }
  apply u.rationalPeriodInclusion_injective P.X
  change incl (P.rationalEquiv (a * b)) =
    incl (u.rationalPeriodMap (P.action a).asHom (P.rationalEquiv b))
  rw [← u.rationalCoordinateDifferential_period, P.rationalEquiv_inclusion,
    P.rationalEquiv_inclusion, P.action_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Taking real periods recovers the Lie identification in the actual
algebraization. -/
theorem realRegularPeriodEquiv_eq :
    u.realRegularPeriodEquiv P.action P.regularPeriodEquiv = P.lieEquiv := by
  refine LinearEquiv.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    rw [ComplexExponentialSystem.realRegularPeriodEquiv_tmul]
    change r • incl (P.rationalEquiv a) = _
    rw [P.rationalEquiv_inclusion, ← P.lieEquiv.map_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- In the recovered period coordinates, the actual right complex
structure is the conjugate regular Hodge structure. -/
theorem realRegularPeriodHom_eq :
    u.realRegularPeriodHom P.action P.regularPeriodEquiv = conjugateHom H.hom := by
  apply Complex.algHom_ext
  apply P.lieEquiv.injective
  have he := u.realRegularPeriodHom_apply P.action P.regularPeriodEquiv Complex.I (1 : B)
  rw [P.realRegularPeriodEquiv_eq, one_mul] at he
  simpa only [one_mul, ← P.complex_structure 1] using he

/-- The characteristic polynomial of the actual rational differential
has the Harris–Taylor conjugated coefficients. -/
theorem lieCharpoly (a : A) :
    (u.rationalCoordinateDifferential (P.action a).asHom).charpoly =
      (D.kottwitzHodgeCharpoly C a).map Complex.conjAe.toRingHom := by
  rw [← u.regularPeriodHodgeLieCharpoly P.action P.regularPeriodEquiv,
    P.realRegularPeriodHom_eq, charpoly_conjugateHom, H.determinant]

end Langlands.Shimura.PEL.HarrisHodgeAlgebraization
