import Langlands.LocalFactor.ArchimedeanGamma
import Langlands.LocalFactor.ArchimedeanPresentation

/-! # Archimedean epsilon products and the complex over real lambda factor -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean

noncomputable section

/-- On a real induced summand, invert the inducing character on the complex Weil group. -/
def dualRealBlock : RealBlock → RealBlock
  | .character d => .character d.inverse
  | .induced d => .induced d.inverse

/-- The induction quotient for the trivial character, with trace scale `a` and
Haar scale `c²` on the complex side. -/
def complexRealLambda (a : ℝˣ) (c : NNReal) (hc : 0 < c) : ℂˣ :=
  ComplexCharacterData.trivial.realInducedEpsilon a c hc (1/2) /
    ComplexCharacterData.trivial.epsilon (realToComplex a) (c ^ 2) (pow_pos hc _) (1/2)

/-- The epsilon products for the self-dual scales and the induction quotient
for arbitrary compatible scales. The products use one additive character on
both sides of reflection. -/
def ArchimedeanProductStatement : Prop :=
  (∀ (ds : List ComplexCharacterData) (a : ℂˣ) (c : NNReal) (hc : 0 < c),
    (c : ℝ) = ‖(a : ℂ)‖ → ∀ s : ℂ,
    complexEpsilon ds a c hc s *
      complexEpsilon (ds.map ComplexCharacterData.inverse) a c hc (1 - s) =
        (ds.map fun d => d.character (-1)).prod) ∧
  (∀ (xs : List RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c),
    (c : ℝ) ^ 2 = |(a : ℝ)| → ∀ s : ℂ,
    realEpsilon xs a c hc s * realEpsilon (xs.map dualRealBlock) a c hc (1 - s) =
      (xs.map fun x => x.determinant (-1)).prod) ∧
  (∀ (a : ℝˣ) (c : NNReal) (hc : 0 < c),
    (complexRealLambda a c hc : ℂ) = (realSign a : ℂ) * Complex.I ∧
    complexRealLambda a c hc ^ 2 = -1 ∧ complexRealLambda a c hc ^ 4 = 1 ∧
    ∀ (d : ComplexCharacterData) (s : ℂ),
      d.realInducedEpsilon a c hc s = complexRealLambda a c hc *
        d.epsilon (realToComplex a) (c ^ 2) (pow_pos hc _) s)

end

end Langlands.Endoscopy.GenericIntertwining
