import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning

/-! # Galois-compatible pinnings of quasi-split groups over an algebraic closure -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A quasi-split group `G` over a field `k` of characteristic zero has, over an algebraic
closure `K` of `k`, a split pinning whose torus descends to `k` and whose simple roots, pinning
vectors and normalized root maps are permuted compatibly by every `σ ∈ Aut(K/k)`. -/
def QuasiSplitClosurePinningStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [IsAlgClosure k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom],
    IsQuasiSplit G → Nonempty (GaloisCompatiblePinningData k K G)

end Langlands.GroupScheme
