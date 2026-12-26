import Langlands.Stabilization.Singular.SignModelRestriction

/-! # Product of the local group signs for a global group -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open NumberField IsDedekindDomain
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The sign computed over the standard algebraic closure. The fallback only
serves to define the function outside the existence assertion below. -/
def groupSign (F : Type) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) : ℤˣ :=
  if h : ∃ ε, HasGroupSign F (AlgebraicClosure F) G ε then h.choose else 1

/-- Characterization of the selected value and the global product law,
allowing independently presented local groups isomorphic to the completions. -/
def GroupSignProductStatement : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → (∀ ε, HasGroupSign F (AlgebraicClosure F) G ε ↔ ε = groupSign F G) ∧
    ∀ (H : GroupScheme (Spec (CommRingCat.of F))), (G ≅ H) → groupSign F H = groupSign F G) ∧
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G →
    ∀ (V : ∀ v : HeightOneSpectrum (𝓞 F), GroupScheme (Spec (CommRingCat.of (v.adicCompletion F))))
      (W : ∀ w : InfinitePlace F, GroupScheme (Spec (CommRingCat.of w.Completion))),
    (∀ v, Nonempty (baseChanged F (v.adicCompletion F) G ≅ V v)) →
    (∀ w, Nonempty (baseChanged F w.Completion G ≅ W w)) →
    let e := fun v : HeightOneSpectrum (𝓞 F) => groupSign (v.adicCompletion F) (V v)
    let a := fun w : InfinitePlace F => groupSign w.Completion (W w)
    (Function.mulSupport e).Finite ∧ (∏ᶠ v, e v) * ∏ w, a w = 1

end Langlands.Stabilization.Singular
