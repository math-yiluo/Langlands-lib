import Langlands.Endoscopy.Tempered.SplitKernelCoefficientsStatement
import Langlands.Endoscopy.Tempered.EvenRegularFiltrationStatement

/-! # Regular coefficients in the even orthogonal matrix model -/

namespace Langlands.Endoscopy
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered LieKernel HarmonicAnalysis Generic
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

universe i v o k

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000

namespace EvenOrthogonal

/-- Pull back the scaled Whittaker character by a similitude carrying the given element
of the Lie algebra to the half-shift. -/
def WhittakerAt {F : Type} [NontriviallyNormedField F] [CharZero F] (m : ℕ) (d : Fˣ)
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ) (y : lieSpace m d)
    (V : Subgroup (evenPoints m d)) (ξ : V →* ℂˣ) : Prop :=
  let H := evenPoints m d
  ∃ (P : (Matrix (Index m) (Index m) F)ˣ) (r : Fˣ) (φ : H ≃ₜ* H),
    P.valᵀ * gram m d * P.val = (r : F) • gram m d ∧
    P.val * y.val * (P⁻¹).val = (2 : F)⁻¹ • EvenShift.shift m F ∧
    (∀ g, (φ g).val = P * g.val * P⁻¹) ∧ V = (evenUnipotent m d).comap φ.toMonoidHom ∧
    ∀ (g : V) (h : evenUnipotent m d), φ g = h → ξ g = evenWhittaker m d ψ c h

end EvenOrthogonal

open EvenOrthogonal in
/-- The even orthogonal kernel with scaled trace pairing and Whittaker tests
at all regular nilpotents, for any rational exponential chart at zero. -/
def Tempered.EvenKernelCoefficientsStatement : Prop :=
  ∀ {F K : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosure F K] (m : ℕ) (d : Fˣ),
    letI := evenAdjoint m d
    ClassicalKernelCoefficients.{i,v,o,k} K
      (FormIsometry.inclusion (R := CommRingCat.of F) (gram m d) True)
      (evenPoints m d) (lieSpace m d) (fun y => IsNilpotent y.val ∧ y.val ^ (2*m) ≠ 0)
      (2*m*(m+1)) (lieTrace m d) (EvenOrthogonal.WhittakerAt m d)

end Langlands.Endoscopy
