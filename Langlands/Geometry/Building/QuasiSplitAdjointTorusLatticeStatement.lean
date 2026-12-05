import Langlands.Geometry.Building.QuasiSplitChevalleyPoints
import Langlands.Geometry.Building.QuasiSplitAdjointTorusTranslation

/-! # The image of the adjoint torus in the translations of a quasi-split apartment -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- KP Lemma 6.4.10, second sentence. For a Galois-compatible pinning `P` whose torus represents
the centralizer of the maximal split torus `B.S` and is a closed subgroup of `G`, a real
cocharacter `w` of `B.S` lies in the
image `ω(T_ad(k))` of the rational points of the adjoint torus, in the form
`IsAdjointTorusTranslation`, exactly when `a(w)` lies in the value group `v_a ℤ` of the field of
definition of a lift of `a`, for every nondivisible relative root `a`. -/
def QuasiSplitAdjointTorusLatticeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion) (w : V B.S),
    B.IsAdjointTorusTranslation hH P hj w ↔ B.IsRootFieldLatticeTranslation hv hH P hj w

end Langlands.Geometry.Building
