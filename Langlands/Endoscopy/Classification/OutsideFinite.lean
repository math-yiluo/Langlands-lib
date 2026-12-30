import Langlands.Endoscopy.Classification.IdentityFactors
import Langlands.Representation.Character.CornerTrace

/-! # Compact open tests for the exceptional finite places -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Hecke
open scoped Classical
set_option autoImplicit false
universe g r o

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- The normalized indicator, extended by zero outside the identity subgroup. -/
def levelTest (K : OpenSubgroup H.X) (hc : IsCompact (K : Set H.X)) (hi : K ≤ H.identity) :
    H.IdentityTest :=
  ⟨HeckeAlgebra.normalizedIndicator H.haar K hc, fun x hx => by
    have hn : x ∉ K := fun hx' => hx (hi hx')
    rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hn, mul_zero]⟩

/-- An unsigned sum over occurrences of admissible smooth representations,
allowing reducible representations and repetitions. -/
def finiteSum {J : Type o} [Fintype J] (V : J → SmoothRep.{0,g,r} ℂ H.X)
    (h : ∀ j, (V j).IsAdmissible) (t : H.IdentityTest) : ℂ :=
  ∑ j, Character.distribution H.haar (V j).representation (h j) t.val

end LocalGroup

/-- Normalized indicators are their own convolution squares and give the sum
of dimensions of fixed spaces. A single nonzero member ensures nonvanishing
at some compact open level inside any prescribed open subgroup. -/
def OutsideFiniteStatement : Prop :=
  ∀ (H : LocalGroup.{g}) {J : Type o} [Fintype J] (V : J → SmoothRep.{0,g,r} ℂ H.X)
    (h : ∀ j, (V j).IsAdmissible),
    (∀ (K : OpenSubgroup H.X) (hc : IsCompact (K : Set H.X)) (hi : K ≤ H.identity),
      let t := H.levelTest K hc hi
      TestFunction.convolution H.haar (TestFunction.adjoint t.val) t.val = t.val ∧
      H.finiteSum V h t = ((∑ j, Module.finrank ℂ
        (fixedVectors (V j).representation K.toSubgroup) : ℕ) : ℂ)) ∧
    (∀ j, Nontrivial (V j) → ∀ U : OpenSubgroup H.X,
      ∃ (K : OpenSubgroup H.X) (hc : IsCompact (K : Set H.X)) (hi : K ≤ H.identity),
        K ≤ U ∧ H.finiteSum V h (H.levelTest K hc hi) ≠ 0)

end Langlands.Endoscopy.Classification
