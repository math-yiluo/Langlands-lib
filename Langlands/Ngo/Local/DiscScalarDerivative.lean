import Langlands.GroupScheme.GeneralLinearDualNumber
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-! # Logarithmic integrality of coefficient derivatives -/

universe u
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- A first-order deformation of the coefficient field extends coefficientwise to
the disc and then to the punctured disc. Every scalar logarithmic derivative is
integral for this extension. -/
def DiscScalarDerivativeStatement : Prop :=
  ∀ {k K F : Type u} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F] [Algebra (PowerSeries K) F] [IsScalarTower k (PowerSeries K) F]
    [IsFractionRing (PowerSeries K) F]
    (d : K →ₐ[k] DualNumber K), (∀ a, (d a).fst = a) →
    let i := IsScalarTower.toAlgHom k (PowerSeries K) F
    ∃ (dO : PowerSeries K →ₐ[k] DualNumber (PowerSeries K))
      (dF : F →ₐ[k] DualNumber F),
      (∀ a, (dO a).fst = a) ∧ (∀ a, (dF a).fst = a) ∧
      (∀ a n, PowerSeries.coeff n (dO a).snd = (d (PowerSeries.coeff n a)).snd) ∧
      (∀ a, dF (i a) = GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of k) i (dO a)) ∧
      ∀ a : Fˣ, ∃ c : PowerSeries K, (dF (a : F)).snd = (a : F) * i c

end Langlands.Ngo.Local
