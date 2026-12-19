import Langlands.Ngo.Counting.CoverDescent
import Langlands.Ngo.Counting.FiniteTypeTrace

/-! # Comparing character spaces of finite type orbit quotients -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- The canonical comparison for a finite-index refinement, with compact
supports and pullbacks satisfying cover localization and separated comparison. -/
def FiniteTypeTransferStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (D : CompactExtension ℓ k) (T : D.EtalePullback),
    T.AgreesOnSeparated → T.HasLocalization →
    ∀ (G Q' Q : CommGroupScheme (Spec (.of k)))
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q'.X.hom] [LocallyOfFiniteType Q.X.hom]
      (L' L : DiscreteSubgroup k G), L'.points ≤ L.points →
      (L'.points.subgroupOf L.points).FiniteIndex →
      ∀ (q' : G.toGrp ⟶ Q'.toGrp) (q : G.toGrp ⟶ Q.toGrp),
        IsGroupQuotient L' q' → IsGroupQuotient L q →
        ∀ (X Y' Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
          [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom]
          [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
          (a : SchemeAction G.toGrp X) (b' : SchemeAction Q'.toGrp Y')
          (b : SchemeAction Q.toGrp Y) (π' : X ⟶ Y') (π : X ⟶ Y),
          HasQuasiCompactGeometricStabilizers k G a →
          IsOrbitQuotient L' a π' → IsOrbitQuotient L a π →
          IsActionMap a b' q' π' → IsActionMap a b q π →
          (∃! r : Y' ⟶ Y, π' ≫ r = π) ∧
          ∀ r : Y' ⟶ Y, π' ≫ r = π →
            ∃ (hr : IsFinite r.left) (he : Etale r.left) (hs : Surjective r.left),
              letI := hr
              letI := he
              letI := hs
              ∀ (χ' : geometricPoints k Q' →* (PadicAlgCl ℓ)ˣ)
                (χ : geometricPoints k Q →* (PadicAlgCl ℓ)ˣ),
                (∀ g, χ' (geometricHom k G Q' q' g) = χ (geometricHom k G Q q g)) →
                ∃! e : ∀ i : ℤ, D.characterSpace Q' b' χ' i ≃ₗ[PadicAlgCl ℓ]
                    D.characterSpace Q b χ i,
                  (∀ i v, T.map r i (e i v).val = v.val) ∧
                  ∀ (F' : D.CharacterOperators Q' b' χ') (F : D.CharacterOperators Q b χ),
                    D.IsCharacterFrobenius Q' b' χ' F' → D.IsCharacterFrobenius Q b χ F →
                    ∀ i v, e i (F' i v) = F i (e i v)

end Langlands.Ngo.Counting
