import Langlands.Shimura.PEL.HarrisComplexHodgeRecognition
import Langlands.AbelianScheme.Tate.ComplexRegularWeilFrames

/-! # Regular periods of Weil-framed complex polarized actions -/

noncomputable section

open NumberField _root_.Algebra CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL

open Global

/-- The rational numbers embed in the finite adeles. -/
theorem finiteAdeles_algebraMap_injective :
    Function.Injective (algebraMap ℚ (FiniteAdeles ℚ)) := by
  have : Nontrivial (FiniteAdeles ℚ) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers ℚ)
    let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
      ⟨M, hM.isPrime,
        Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField (K := ℚ))⟩
    let ev : FiniteAdeles ℚ →+* v.adicCompletion ℚ := RestrictedProduct.evalRingHom _ v
    exact ev.domain_nontrivial
  exact (algebraMap ℚ (FiniteAdeles ℚ)).injective

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af

namespace HarrisRegularPeriod

/-- A symmetric rational unit `s` with complex-action data for its twist,
together with a finite-adelic unit `g` satisfying `g s σ(g) = c` for a
finite-adelic unit `c`, is a regular period. The real factorization of `s`
comes from the real Hodge comparison, and `s = c g⁻¹ σ(g⁻¹)` gives the
finite factorization. -/
def ofFrameEquation (hreal : HarrisRealHodgeComparisonStatement D C) (s : Aˣ)
    (hsym : σ (s : A) = (s : A)) (H : HarrisRegularHodge D C s) (g : Bfˣ)
    (hg : ∃ c : Afˣ, g * regularUnitDiagonal Af s * (σf).units g =
      AlgebraInvolution.scalarUnits c) : HarrisRegularPeriod D C where
  form :=
    { unit := s
      symmetric := hsym
      real_factor := (hreal s hsym H).imp fun _ hx => hx.1
      finite_factor := by
        obtain ⟨c, hc⟩ := hg
        refine ⟨c, g⁻¹, ?_⟩
        have h1 : regularUnitDiagonal Af s =
            AlgebraInvolution.scalarUnits c * g⁻¹ * (σf).units g⁻¹ := by
          rw [(σf).units_inv, (AlgebraInvolution.scalarUnits_commute c g⁻¹).eq, ← hc]
          group
        exact congrArg Units.val h1 }
  hodge := H
  frame := g
  frame_similitude := hg

omit [IsScalarTower ℚ F A] in
@[simp] theorem ofFrameEquation_unit (hreal : HarrisRealHodgeComparisonStatement D C)
    (s : Aˣ) (hsym : σ (s : A) = (s : A)) (H : HarrisRegularHodge D C s) (g : Bfˣ)
    (hg : ∃ c : Afˣ, g * regularUnitDiagonal Af s * (σf).units g =
      AlgebraInvolution.scalarUnits c) :
    (ofFrameEquation D C hreal s hsym H g hg).form.unit = s := rfl

omit [IsScalarTower ℚ F A] in
@[simp] theorem ofFrameEquation_hodge_hom (hreal : HarrisRealHodgeComparisonStatement D C)
    (s : Aˣ) (hsym : σ (s : A) = (s : A)) (H : HarrisRegularHodge D C s) (g : Bfˣ)
    (hg : ∃ c : Afˣ, g * regularUnitDiagonal Af s * (σf).units g =
      AlgebraInvolution.scalarUnits c) :
    (ofFrameEquation D C hreal s hsym H g hg).hodge.hom = H.hom := rfl

omit [IsScalarTower ℚ F A] in
@[simp] theorem ofFrameEquation_frame (hreal : HarrisRealHodgeComparisonStatement D C)
    (s : Aˣ) (hsym : σ (s : A) = (s : A)) (H : HarrisRegularHodge D C s) (g : Bfˣ)
    (hg : ∃ c : Afˣ, g * regularUnitDiagonal Af s * (σf).units g =
      AlgebraInvolution.scalarUnits c) :
    (ofFrameEquation D C hreal s hsym H g hg).frame = g := rfl

end HarrisRegularPeriod

section Weil

open Langlands.AbelianScheme Langlands.AbelianScheme.ComplexExponentialSystem
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.Shimura.RegularHodge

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
  (i : A →ₐ[ℚ] Rationalization.End X)
  (h : RationalProfiniteIntegerAdeleComparison)

local notation "DX" => dualAbelianSchemeFromEvaluation X hX geometry preservation MX
  evaluation stability composition unitCoherence associativity comparison symmetry
local notation "finiteValue" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability X (u.obj X) hX geometry MX
  evaluation
local notation "ψ" => D.harrisHodgePELForm C
local notation "Frame" => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability hX geometry MX evaluation compatibility

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Let the Riemann form `Ω` and the polarization `lam` be linked by the
finite Weil–Riemann formula `hB`. If the actual Tate module admits a frame
that is Weil-compatible for `lam` and the Harris trace form, then the
normalized period form of `Ω` has as left adjoint the positive involution of
the auxiliary skew-twisted algebra `D.harrisHodgePELAlgebra C` (the left
adjoint of the Harris trace form; the original Harris involution is its right
adjoint). -/
theorem normalizedRegularForm_respectsInvolution (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (lam : X ⟶ DX) (f : u.RegularPeriodFrame i)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (η : Frame lam h i A ψ (𝟙 ComplexBase)) :
    FormRespectsInvolution (D.harrisHodgePELAlgebra C).rationalInvolution
      (u.normalizedRegularForm i f Ω) := by
  obtain ⟨c, hc⟩ := u.periodFrameUnit_normalizedForm preservation composition unitCoherence
    associativity comparison symmetry stability compatibility hX geometry MX evaluation i h
    ε hε lam f Ω hB ψ η
  intro b x y
  exact leftAdjoint_of_regularFrame (D.harrisHodgePELAlgebra C).involution ψ
    (u.normalizedRegularForm i f Ω) (D.harrisHodgePELForm_left C) Af
    finiteAdeles_algebraMap_injective _ (c : Af) hc b x y

omit [Module.Finite ℚ A] in
/-- Let the Riemann form `Ω` and the polarization `lam` be linked by the
finite Weil–Riemann formula `hB`. If the normalized period form of `Ω` is the
twist of the Harris trace form by `s`, the frame unit of every frame
Weil-compatible for `lam` satisfies the frame equation `g s σ(g) = c` of the
twisted form. -/
theorem periodFrameUnit_frameEquation (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (lam : X ⟶ DX) (f : u.RegularPeriodFrame i)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (s : Aˣ) (hs : u.normalizedRegularForm i f Ω = regularFormTwist ψ s)
    (η : Frame lam h i A ψ (𝟙 ComplexBase)) :
    ∃ c : Afˣ, u.periodFrameUnit i h f η.1 * regularUnitDiagonal Af s *
        (σf).units (u.periodFrameUnit i h f η.1) = AlgebraInvolution.scalarUnits c := by
  obtain ⟨c, hc⟩ := u.periodFrameUnit_form preservation composition unitCoherence
    associativity comparison symmetry stability compatibility hX geometry MX evaluation i h
    ε hε lam f Ω hB ψ s hs η
  exact ⟨c, Units.ext (frame_mul_eq_of_form D C Af _ s (c : Af) hc)⟩

/-- The regular period of a Weil-compatible frame, for a Riemann form `Ω`
linked to the polarization by the finite Weil–Riemann formula `hB`, a supplied
symmetric twist unit `s` of the normalized period form and a supplied Hodge
structure `H` for that twist. It verifies the local form conditions (the real
factor from the real Hodge comparison `hreal`, the finite factor from the
frame equation) and records `s`, `H` and the frame unit of the Weil frame.
Nothing here relates `H` to the period complex structure; that comparison is
`exists_weilFramePeriod`. -/
def weilFramePeriod (hreal : HarrisRealHodgeComparisonStatement D C) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (lam : X ⟶ DX) (f : u.RegularPeriodFrame i)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (s : Aˣ) (hsym : σ (s : A) = (s : A)) (H : HarrisRegularHodge D C s)
    (hs : u.normalizedRegularForm i f Ω = regularFormTwist ψ s)
    (η : Frame lam h i A ψ (𝟙 ComplexBase)) : HarrisRegularPeriod D C :=
  HarrisRegularPeriod.ofFrameEquation D C hreal s hsym H (u.periodFrameUnit i h f η.1)
    (periodFrameUnit_frameEquation D C preservation composition unitCoherence associativity
      comparison symmetry stability compatibility u hX geometry MX evaluation i h ε hε lam f Ω
      hB s hs η)

/-- Assume the real Hodge comparison `hreal`, a Riemann form `Ω` linked to the
polarization by the finite Weil–Riemann formula `hB`, and Lie characteristic
polynomials equal to the conjugated Kottwitz polynomials. Then every
Weil-compatible frame gives a regular period with the twist unit of the
normalized period form of `Ω`, the conjugated period complex structure and
the frame unit of the Weil frame. -/
theorem exists_weilFramePeriod (hreal : HarrisRealHodgeComparisonStatement D C) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (lam : X ⟶ DX) (f : u.RegularPeriodFrame i)
    (Ω : ComplexRiemannForm (u.obj X).periodLattice)
    (hB : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValue lam n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ Ω.integralForm x y)
    (hdet : ∀ a : A, (u.rationalCoordinateDifferential (i a).asHom).charpoly =
      (D.kottwitzHodgeCharpoly C a).map Complex.conjAe.toRingHom)
    (η : Frame lam h i A ψ (𝟙 ComplexBase)) :
    ∃ x : HarrisRegularPeriod D C,
      u.normalizedRegularForm i f Ω = regularFormTwist ψ x.form.unit ∧
      x.hodge.hom = conjugateHom (u.realRegularPeriodHom i f) ∧
      x.frame = u.periodFrameUnit i h f η.1 := by
  obtain ⟨s, H, hsym, hs, hH⟩ := exists_harrisRegularHodgeOfComplexPeriods D C u i f Ω
    (normalizedRegularForm_respectsInvolution D C preservation composition unitCoherence
      associativity comparison symmetry stability compatibility u hX geometry MX evaluation i h
      ε hε lam f Ω hB η) hdet
  exact ⟨weilFramePeriod D C preservation composition unitCoherence associativity comparison
    symmetry stability compatibility u hX geometry MX evaluation i h hreal ε hε lam f Ω hB s
    hsym H hs η, hs, hH, rfl⟩

end Weil

end Langlands.Shimura.PEL
