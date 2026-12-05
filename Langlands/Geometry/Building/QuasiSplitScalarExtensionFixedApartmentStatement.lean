import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension

/-! # The image of the apartment under scalar extension to a finite Galois extension -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- KP §7.9.2: for a finite Galois extension `ℓ/k`, the image of the apartment of the maximal
split torus `S` of the quasi-split group `G` under the scalar extension
`quasiSplitFiniteSeparableExtension` is the set of points of the apartment of the largest split
subtorus `S_ℓ` of `T ×ₖ ℓ` that are fixed by `Gal(ℓ/k)`. Here `T` is the torus of the
Galois-compatible pinning `P`, which represents the centralizer of `S`, and `C` is building data
for `G ×ₖ ℓ` on `S_ℓ`. A point `y` of the apartment of `S_ℓ` is a root-function family, and it is
fixed by `σ ∈ Gal(ℓ/k)` when `y_{σ b}(σ g) = y_b(g)` for every character `b` of `S_ℓ` and every
`g ∈ G(ℓ)`. The transform `σ b` is described through characters of `T ×ₖ ℓ`: some positive
multiple `n • b` is the restriction of a character `c` of `T ×ₖ ℓ`, and `σ b` is the character
`b'` with `n • b'` the restriction of the Galois transform of `c`. Restriction of characters
from `T ×ₖ ℓ` to `S_ℓ` need not be surjective, so the multiple `n` is needed. -/
def QuasiSplitScalarExtensionFixedApartmentStatement : Prop :=
  ∀ (k ℓ : Type u) [Field k] [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ] [IsGalois k ℓ]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (K : Type u) [Field K] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
    [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion)
    (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ)
      (baseChanged k ℓ G))
    (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
    (ha : IsLargestSplitSubtorus a)
    (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)
    (y : C.Apartment),
    (∃ x : B.Apartment,
        (quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa).embedding
          (B.apartmentMap x) = C.apartmentMap y) ↔
      ∀ (σ : ℓ ≃ₐ[k] ℓ)
        (c : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus))
        (n : ℕ) (b b' : characterLattice C.S), 0 < n →
        characterLattice.comapHom a c = n • b →
        characterLattice.comapHom a (characterLattice.galoisRepresentation k ℓ P.torus σ c) =
          n • b' →
        ∀ g : rationalPoints (baseChanged k ℓ G),
          y.val b' (rationalConjugate k ℓ G σ g) = y.val b g

end Langlands.Geometry.Building
