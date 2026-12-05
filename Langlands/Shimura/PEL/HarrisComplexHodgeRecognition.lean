import Langlands.AbelianScheme.ComplexNormalizedRegularForm
import Langlands.Shimura.PEL.ComplexHodgeLieComparison
import Langlands.Shimura.PEL.HarrisRegularPeriod
import Langlands.Shimura.PEL.RegularFormScalarChange

/-! # Recognizing a normalized Harris Hodge structure from actual periods -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.AbelianScheme
open Langlands.Shimura.RegularHodge

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  (i : A →ₐ[ℚ] End0 X)
  (f : u.RegularPeriodFrame i)
  (Ω : ComplexRiemannForm (u.obj X).periodLattice)

local notation "σ" => D.rationalInvolution
local notation "ψ" => D.harrisHodgePELForm C
local notation "ψX" => u.normalizedRegularForm i f Ω
local notation "k" => u.realRegularPeriodHom i f

/-- The normalized rational form and complex structure of a polarized
period realization recover the symmetric trace-form twist and its
actual regular Hodge structure. -/
theorem exists_harrisRegularHodgeOfComplexPeriods
    (hadj : FormRespectsInvolution (D.harrisHodgePELAlgebra C).rationalInvolution ψX)
    (hdet : ∀ a : A, (u.rationalCoordinateDifferential (i a).asHom).charpoly =
      (D.kottwitzHodgeCharpoly C a).map Complex.conjAe.toRingHom) :
    ∃ (s : Aˣ) (H : HarrisRegularHodge D C s),
      σ (s : A) = (s : A) ∧ ψX = regularFormTwist ψ s ∧ H.hom = conjugateHom k := by
  obtain ⟨s, ⟨hs, he⟩, _⟩ := existsUnique_regularFormTwist
    (D.harrisHodgePELAlgebra C).rationalInvolution σ ψ
    (D.harrisHodgePELForm_left C) (D.harrisHodgePELForm_right C)
    (D.harrisHodgePELForm_nondegenerate C) (D.harrisHodgePELForm_isAlt C)
    ψX (u.normalizedRegularForm_nondegenerate i f Ω) (u.normalizedRegularForm_isAlt i f Ω) hadj
  have hr : harrisRealTwist D C s = (ψX).baseChange ℝ := by
    rw [he, regularFormTwist_baseChange ψ s ℝ]
    rfl
  have hconj : Complex.conjAe.toRingHom.comp Complex.conjAe.toRingHom = RingHom.id ℂ := by
    ext z
    exact star_star z
  let H : HarrisRegularHodge D C s :=
    { hom := conjugateHom k
      bilinear := fun x y => by
        rw [hr]
        exact u.normalizedRegularForm_complex_invariant i f Ω x y
      positive := fun x hx => by
        rw [hr]
        exact u.normalizedRegularForm_positive i f Ω x hx
      determinant := fun a => by
        rw [charpoly_conjugateHom, u.regularPeriodHodgeLieCharpoly i f, hdet,
          Polynomial.map_map, hconj, Polynomial.map_id] }
  exact ⟨s, H, hs, he, rfl⟩

end Langlands.Shimura.PEL
