import Langlands.Ngo.Local.TameTorusQuotient

/-! # Transport of the tame quotient formula -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative

universe u v w u' v' w'

/-- Compatibility over the disc, allowing an action on constants. -/
def TameBaseCompatible {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (PowerSeries K) L] {K' : Type u'} {L' : Type v'} [Field K'] [Field L']
    [Algebra (PowerSeries K') L'] (f : K →+* K') (F : L →+* L') : Prop :=
  (algebraMap (PowerSeries K') L').comp (PowerSeries.map f) =
    F.comp (algebraMap (PowerSeries K) L)

/-- Transport under a compatible field map of equal splitting degrees, a change of
cyclic generator by a coprime power, and pullback along a map of character groups. -/
def TameTransportStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
    {K' : Type u'} {L' : Type v'} [Field K'] [Field L']
    [Algebra (LaurentSeries K') L'] [Algebra (PowerSeries K') L']
    [IsScalarTower (PowerSeries K') (LaurentSeries K') L']
    [FiniteDimensional (LaurentSeries K') L'] (d : Coordinates K' L')
    (f : K →+* K') (F : L →+* L'), TameBaseCompatible f F →
    let n := Module.finrank (LaurentSeries K) L
    n = Module.finrank (LaurentSeries K') L' →
      (∀ t, tameOrder d (Units.map F.toMonoidHom t) = tameOrder c t) ∧
      (∀ t, tameOrder c t = 1 →
        tameLeading d (Units.map F.toMonoidHom t) = Units.map f.toMonoidHom (tameLeading c t)) ∧
      ∀ {X : Type w} [AddCommGroup X] {X' : Type w'} [AddCommGroup X']
        (s : Module.End ℤ X) (s' : Module.End ℤ X') (b : X' →ₗ[ℤ] X)
        (ζ : Kˣ) (a : ℕ), s ^ n = 1 → ζ ^ n = 1 → Nat.Coprime a n →
        (∀ x, b (s' x) = (s ^ a) (b x)) →
        ∀ (p : Multiplicative X →* Lˣ) (y : X →ₗ[ℤ] ℤ), tameRepresents c ζ s p y →
          tameRepresents d (Units.map f.toMonoidHom ζ ^ a) s'
            ((Units.map F.toMonoidHom).comp (p.comp b.toAddMonoidHom.toMultiplicative)) (y.comp b)

end Langlands.Ngo.Local
