import Langlands.Geometry.Building.QuasiSplitChevalleyPoints
import Langlands.Geometry.Building.QuasiSplitAdjointTorusTranslation

/-! # Chevalley points are the adjoint-torus translates of a Chevalley point -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- KP Proposition 6.1.22. Let `o` be the unadjusted Chevalley point of a Galois-compatible
pinning `P` whose torus represents the centralizer of the maximal split torus `B.S`. For a real
cocharacter `w` of `B.S`, the translate `o + w` is a Chevalley point exactly when `w` lies in
the image `ω(T_ad(k))` of the rational points of the adjoint torus, in the form
`IsAdjointTorusTranslation`. -/
def QuasiSplitChevalleyTranslationStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion) (w : V B.S),
    B.IsChevalleyPoint hv hH ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc) ↔
      B.IsAdjointTorusTranslation hH P hj w

end Langlands.Geometry.Building
