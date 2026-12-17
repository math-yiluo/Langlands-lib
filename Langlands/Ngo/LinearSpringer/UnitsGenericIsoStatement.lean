import Langlands.Ngo.LinearSpringer.SpectralOrder
import Langlands.GroupScheme.FiniteFreeAlgebraUnitsQuotient
import Mathlib.RingTheory.LaurentSeries

/-! # `J → J♭` is an isomorphism over the generic point of the disc -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.LinearSpringer

/-- Let `k` be a field and `P` a monic polynomial of positive degree over `k[[t]]` with
separable generic fibre. For all finite bases `b` of the spectral order `B` and `b'` of its
normalization `B♭` over `k[[t]]`, the homomorphism of unit group schemes
`J = R_{B/k[[t]]} 𝔾_m → J♭ = R_{B♭/k[[t]]} 𝔾_m` induced by `B → B♭` becomes an isomorphism
after base change along `Spec k((t)) → Spec k[[t]]`. -/
def UnitsGenericIsoStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    ∀ {n m : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (B P))
      (b' : Module.Basis (Fin m) (CommRingCat.of (PowerSeries k)) (normalization P)),
      IsIso ((GroupScheme.baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))).map
        (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)))

end Langlands.Ngo.LinearSpringer
