import Langlands.GroupScheme.Rational.InnerDiscrepancyGaloisPull
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Descent of the outer class of a comparison of quasi-split groups -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A geometric comparison of quasi-split groups whose outer class is Galois
invariant has a rational representative in that same outer class. -/
def QuasiSplitAlignmentStatement : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosure F Ω]
    (G H : GroupScheme (Spec (CommRingCat.of F))), IsQuasiSplit G → IsQuasiSplit H →
    ∀ E : (GroupScheme.baseChange (algebraBaseMap F Ω)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap F Ω)).obj H,
      (∀ σ : Gal(Ω/F), IsFppfInnerEquivalent E
        (Descent.pullIso (galoisBaseMap F Ω σ) (galoisBaseMap_over F Ω σ)
          (galoisBaseMap_over F Ω σ) E)) →
      ∃ e : G ≅ H, IsFppfInnerEquivalent E ((GroupScheme.baseChange (algebraBaseMap F Ω)).mapIso e)

end Langlands.Stabilization.Singular
