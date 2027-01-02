import Langlands.Geometry.Building.WildNormOne.CubicLaurent
import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.WildNormOne.LiftFailure

/-! # A wild norm-one point across a tame cubic extension -/

noncomputable section

open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.WildNormOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- A concrete rational point of exact depth `1/4` below and of depth at
least one above, witnessing failure of the lifted preimage equality
simultaneously for `1/4 < r ≤ 1/3`. -/
def CounterexampleStatement : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F) (_ : CharP F 2)
    (l : Type) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
    (_ : IsNonarchimedeanLocalField l) (_ : CharP l 2)
    (_ : Algebra F l) (_ : FiniteDimensional F l) (_ : IsGalois F l)
    (t : Fˣ) (s : lˣ) (ζ : F),
    CubicLaurentPair F l t s ∧ ζ ^ 2 + ζ + 1 = 0 ∧
    algebraMap F l t = (s : l) ^ 3 ∧ localFieldOrder F t = 1 ∧ localFieldOrder l s = 1 ∧
    Module.finrank F l = 3 ∧ IsValuationExtension F l ∧ IsRamificationIndex F l 3 ∧
    ¬ ringChar 𝓀[F] ∣ 3 ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (_ : IsGalois F E) (v : E) (x : rationalPoints (torus F E).toGrp),
      IsQuartic F E t v ∧ (coord F E x : E) = 1 + algebraMap F E (t : F) * v ∧
      HasDepthGap F l (torus F E) x ∧ HasLiftFailure F l (torus F E).toGrp x

end Langlands.Geometry.Building.WildNormOne
