import Langlands.Endoscopy.Weighted.TwistedLeviModel

/-! # The order of a pinned automorphism in the exponential range -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField

universe u

/-- A finite order automorphism preserving a split pinning over an algebraic
  extension has order prime to the residue characteristic. -/
def PinnedOrderStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    WaldspurgerGroupBound F G → ∀ (θ : Aut G), IsOfFinOrder θ →
    ∀ (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
      (P : SplitPinning (baseChanged F L G)) (a : P.Iso P),
      a.groupIso = (GroupScheme.baseChange (baseMap F L)).mapIso θ.asIso →
      (residueChar F).Coprime (orderOf θ)

end Langlands.Endoscopy.Weighted
