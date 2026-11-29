import Langlands.Shimura.Unitary.ClozelOnePlaceExistenceReduction
import Langlands.Shimura.Unitary.UnitaryLocalProfileRealization

/-! # Clozel's prescribed one-split-place division algebra -/

noncomputable section

universe u v

namespace Langlands.Shimura.FiniteUnitary

open NumberField _root_.Algebra

/-- Clozel 1991, Proposition 2.3(i),(ii) with a prescribed split place: a central
simple division algebra of rank `n` over the CM field, with an involution of the
second kind of Harris signature, division above the given split finite place and
quasi-split at every other finite place. -/
theorem clozelOnePlaceExistence (E : Type u) (K : Type v)
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [IsQuadraticExtension E K]
    (n : ℕ) (v₀ : Langlands.Global.FinitePlace E) :
    ClozelOnePlaceExistenceStatement E K n v₀ :=
  clozelOnePlaceExistence_of_localProfile E K (unitaryLocalProfileRealization E K) n v₀

end Langlands.Shimura.FiniteUnitary
