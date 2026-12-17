import Langlands.Ngo.Counting.EtaleTransfer
import Langlands.Ngo.Counting.LatticeRefinement

/-! # Canonical comparison of character cohomology for a refined lattice -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- Inverse pullback gives the canonical isomorphism for any two characters
of the quotient groups inducing the same character on the original group. -/
def LatticeTransferStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G Q' Q : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q'.X.hom] [LocallyOfFiniteType Q.X.hom]
    (L' L : DiscreteSubgroup k G), L'.points ≤ L.points →
    (L'.points.subgroupOf L.points).FiniteIndex →
    ∀ (q' : G.toGrp ⟶ Q'.toGrp) (q : G.toGrp ⟶ Q.toGrp),
      IsGroupQuotient L' q' → IsGroupQuotient L q →
      ∀ (X Y' Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
        [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
        [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
        (a : SchemeAction G.toGrp X) (b' : SchemeAction Q'.toGrp Y')
        (b : SchemeAction Q.toGrp Y) (π' : X ⟶ Y') (π : X ⟶ Y),
        HasQuasiCompactGeometricStabilizers k G a →
        IsOrbitQuotient L' a π' → IsOrbitQuotient L a π →
        IsActionMap a b' q' π' → IsActionMap a b q π →
        (∃! r : Y' ⟶ Y, π' ≫ r = π) ∧
        ∀ r : Y' ⟶ Y, π' ≫ r = π →
          ∃ hr : IsFinite r.left,
            letI := hr
            ∀ (χ' : geometricPoints k Q' →* (PadicAlgCl ℓ)ˣ)
              (χ : geometricPoints k Q →* (PadicAlgCl ℓ)ˣ),
              (∀ g, χ' (geometricHom k G Q' q' g) = χ (geometricHom k G Q q g)) →
              ∃! e : ∀ i : ℤ, compactCharacterSpace ℓ k Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
                  compactCharacterSpace ℓ k Q b χ i,
                (∀ i v, geometricCompactMap ℓ k r i (e i v).val = v.val) ∧
                ∀ (F' : CharacterOperators ℓ k Q' b' χ') (F : CharacterOperators ℓ k Q b χ),
                  IsCharacterFrobenius ℓ k Q' b' χ' F' → IsCharacterFrobenius ℓ k Q b χ F →
                  ∀ i v, e i (F' i v) = F i (e i v)

end Langlands.Ngo.Counting
