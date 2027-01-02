import Langlands.Ngo.Local.DiscScalarDerivative

/-! # Coefficient differentiation through a change of parameter -/

universe u
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- A change of parameter given by a series over the constants commutes
with coefficient derivatives. On the ramified punctured disc the derivative
still vanishes on the Laurent series over the constants. -/
def DiscRamifiedDerivativeStatement : Prop :=
  ∀ {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : K →ₐ[k] L) (τ : PowerSeries K) (φ : PowerSeries L →ₐ[k] PowerSeries L),
    PowerSeries.constantCoeff τ = 0 → (∀ c, φ (PowerSeries.C c) = PowerSeries.C c) →
    φ PowerSeries.X = PowerSeries.mapAlgHom f τ →
    ∀ (d : L →ₐ[k] DualNumber L) (D : PowerSeries L →ₐ[k] DualNumber (PowerSeries L)),
      (∀ a, (d a).fst = a) → (∀ b, (D b).fst = b) → (∀ c, (d (f c)).snd = 0) →
      (∀ b n, PowerSeries.coeff n (D b).snd = (d (PowerSeries.coeff n b)).snd) →
      (∀ b, D (φ b) = GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of k) φ (D b)) ∧
      ∀ {R F E : Type u} [Field R] [Field F] [Field E]
        [Algebra k R] [Algebra k F] [Algebra k E]
        [Algebra (PowerSeries K) R] [IsScalarTower k (PowerSeries K) R]
        [IsFractionRing (PowerSeries K) R]
        [Algebra (PowerSeries L) F] [IsScalarTower k (PowerSeries L) F]
        [IsFractionRing (PowerSeries L) F],
        let i := IsScalarTower.toAlgHom k (PowerSeries L) F
        let r := IsScalarTower.toAlgHom k (PowerSeries K) R
        ∀ (j : PowerSeries L →ₐ[k] E) (g : F →ₐ[k] E) (e : R →ₐ[k] E),
          (∀ b, g (i b) = j (φ b)) → (∀ a, e (r a) = j (PowerSeries.mapAlgHom f a)) →
          ∀ (dF : F →ₐ[k] DualNumber F) (dE : E →ₐ[k] DualNumber E),
            (∀ b, dF (i b) = GeneralLinear.DualNumber.coefficientAlgMap
              (R := CommRingCat.of k) i (D b)) →
            (∀ b, dE (j b) = GeneralLinear.DualNumber.coefficientAlgMap
              (R := CommRingCat.of k) j (D b)) →
            (∀ x, dE (g x) = GeneralLinear.DualNumber.coefficientAlgMap
              (R := CommRingCat.of k) g (dF x)) ∧
            ∀ y, dE (e y) = TrivSqZeroExt.inl (e y)

end Langlands.Ngo.Local
