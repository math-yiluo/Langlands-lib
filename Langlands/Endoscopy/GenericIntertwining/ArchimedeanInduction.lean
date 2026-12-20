import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGrades
import Langlands.Endoscopy.GenericIntertwining.ShahidiCoefficient

/-! # The complex over real correction in an archimedean maximal step -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean Filter
open scoped Topology

/-- Field labels for a group over the reals. -/
inductive RootField where
  | real
  | complex

variable (a : ℝˣ) (c : NNReal) (hc : 0 < c)

def constants : RootField → ℂˣ
  | .real => 1
  | .complex => complexRealLambda a c hc

def sign : RootField → ℂˣ
  | .real => 1
  | .complex => -1

theorem constants_neg (h : ArchimedeanProductStatement) (k : RootField) :
    constants (-a) c hc k = sign k * constants a c hc k := by
  cases k with
  | real => exact (one_mul _).symm
  | complex =>
    apply Units.ext
    simp only [constants, sign, (h.2.2 (-a) c hc).1, (h.2.2 a c hc).1,
      Units.val_neg, coe_realSign, abs_neg, neg_div, Complex.ofReal_neg,
      neg_mul, one_mul]

/-- A unitary root over the reals has two complex extension factors. -/
theorem su_constant (h : ArchimedeanProductStatement) :
    (RankOneFields.su .real .complex).factor (constants a c hc) = -1 := by
  rw [RankOneFields.factor, constants, constants, inv_one, mul_one]
  exact (h.2.2 a c hc).2.1

theorem mixed_iff (h : ArchimedeanProductStatement) (x : ArthurLine RootField)
    {g : List ShahidiGrade} {d s : ℂ} {A B : ℂ → ℂ} (hA : ∃ᶠ z in 𝓝[≠] s, A z ≠ 0)
    (h₁ : LocalCoefficientGerm (x.shahidi (constants (-a) c hc) g d) A B s) :
    LocalCoefficientGerm (x.shahidi (constants a c hc) g d) A B s ↔ x.weyl sign = 1 :=
  x.mixed_iff (constants_neg a c hc h) hA h₁

namespace ComplexBlocks

variable (X : ComplexBlocks)

/-- Use the trace character and the compatible measure scale over the complex field. -/
def upstairs : GradedFactor := X.grade (realToComplex a) (c ^ 2) (pow_pos hc _)

def downstairs : GradedFactor := X.induced.grade a c hc

def correction : ℂˣ := complexRealLambda a c hc ^ X.blocks.length

private theorem induced_L (l : List ComplexCharacterData) :
    realLFactor (l.map RealBlock.induced) = complexLFactor l := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.map_cons, realLFactor_cons, ih, complexLFactor_cons]; rfl

theorem direct_eq : (X.downstairs a c hc).L = (X.upstairs a c hc).L := by
  unfold downstairs upstairs RealBlocks.grade grade RealBlocks.factor factor
  simp only [induced, induced_L]

theorem dual_eq : (X.downstairs a c hc).dual = (X.upstairs a c hc).dual := by
  have hd : X.induced.dual = X.dual.induced := by
    simp only [induced, RealBlocks.dual, dual, List.map_map]
    rfl
  change X.induced.dual.factor = X.dual.factor
  rw [hd]
  exact X.dual.direct_eq a c hc

private theorem induced_eps (h : ArchimedeanProductStatement) (s : ℂ)
    (l : List ComplexCharacterData) :
    realEpsilon (l.map RealBlock.induced) a c hc s = complexRealLambda a c hc ^ l.length *
      complexEpsilon l (realToComplex a) (c ^ 2) (pow_pos hc _) s := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, realEpsilon_cons, ih, complexEpsilon_cons, List.length_cons,
      pow_succ' (complexRealLambda a c hc), RealBlock.epsilon,
      (h.2.2 a c hc).2.2.2 d s, mul_mul_mul_comm]

theorem epsilon_eq (h : ArchimedeanProductStatement) (s : ℂ) :
    (X.downstairs a c hc).eps.val s = X.correction a c hc * (X.upstairs a c hc).eps.val s :=
  induced_eps a c hc h s X.blocks

theorem gamma_eq (h : ArchimedeanProductStatement) (s : ℂ) :
    (X.downstairs a c hc).gamma s = (X.correction a c hc : ℂ) * (X.upstairs a c hc).gamma s := by
  rw [GradedFactor.gamma, GradedFactor.gamma, X.epsilon_eq a c hc h, Units.val_mul,
    X.direct_eq, X.dual_eq, mul_assoc, mul_div_assoc]

end ComplexBlocks
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
