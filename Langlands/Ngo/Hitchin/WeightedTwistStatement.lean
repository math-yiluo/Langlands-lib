import Langlands.Ngo.Hitchin.WeightedLinearization

/-! # Homogeneous coordinates on a scalar twist

Ngô, §4.2.3 and Lemma 4.7.2. Tensor the weight summands with the
corresponding powers of the twisting line bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin

/-- Any model of the twist admits a natural presentation by the twisted
summands, with the original coordinates in every line frame. -/
def WeightedTwistStatement : Prop :=
  ∀ (Y : Scheme.{u}) (C : Over Y) (δ : Dilation C) (I : Type u) (E : I → Y.Modules)
    (w : I → ℕ) (L : WeightedLinearization δ E w) (D : LineBundle Y) (T : LineTwist δ D),
    ∃ A : LinearStructure T.bundle (fun i => tensorObj (E i) (tensorPow D.obj (w i))),
      L.Compatible T A

end Langlands.Ngo.Hitchin
