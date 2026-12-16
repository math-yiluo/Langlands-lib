import Langlands.Ngo.LinearSpringer.SpectralOrder
import Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie
import Mathlib.RingTheory.Length

/-! # The Lie algebra colength of `B^× → (B♭)^×` over the disc -/

universe u

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo.LinearSpringer

open Langlands.GroupScheme

/-- For a monic `P` of positive degree with separable generic fibre, the normalization `B♭` has
a basis over `k[[t]]` indexed by `Fin (deg P)`. For all finite bases of the spectral order `B`
and of `B♭`, the unit group schemes `J = R_{B/k[[t]]} 𝔾_m` and `J♭ = R_{B♭/k[[t]]} 𝔾_m`, and the
homomorphism `J → J♭` induced by `B → B♭`, the cokernel of the Lie algebra map
`Lie J → Lie J♭` over `k[[t]]` has finite length, equal to Serre's invariant `δ`. -/
def UnitsLieColengthStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    Nonempty (Module.Basis (Fin P.natDegree) (PowerSeries k) (normalization P)) ∧
    ∀ {n m : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (B P))
      (b' : Module.Basis (Fin m) (CommRingCat.of (PowerSeries k)) (normalization P)),
      IsFiniteLength (PowerSeries k)
          (Additive (lieKernel (FiniteFreeAlgebraUnits.groupScheme b') (PowerSeries k)) ⧸
            LinearMap.range (Lie.targetMapLinear
              (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)) (PowerSeries k))) ∧
        Module.length (PowerSeries k)
          (Additive (lieKernel (FiniteFreeAlgebraUnits.groupScheme b') (PowerSeries k)) ⧸
            LinearMap.range (Lie.targetMapLinear
              (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)) (PowerSeries k))) =
          (delta P hP : ℕ∞)

end Langlands.Ngo.LinearSpringer
