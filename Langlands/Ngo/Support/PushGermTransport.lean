import Langlands.Ngo.Nonstandard.CapPullResidue

/-! # Transport of geometric germs along the image of a specialization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support

/-- A specialization with transport of germs induces one on the base.
With algebraic residue extensions, bijectivity on each pulled module
implies bijectivity on that module at the image points. -/
def PushGermTransportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X Y : Scheme.{u}) (g : Y ⟶ X) (s t : Y),
    (g.residueFieldMap s).hom.IsIntegral → (g.residueFieldMap t).hom.IsIntegral →
    ∀ (f : residueProEtalePoint Y s ⟶ residueProEtalePoint Y t)
      (α : fiber ℓ Y t ⟶ fiber ℓ Y s), TransportsGeometricGerms ℓ Y s t f α →
      ∃ (j : residueProEtalePoint X (g s) ⟶ residueProEtalePoint X (g t))
        (β : fiber ℓ X (g t) ⟶ fiber ℓ X (g s)),
        TransportsGeometricGerms ℓ X (g s) (g t) j β ∧
        ∀ M : Modules ℓ X, Function.Bijective (α.app ((upperStar (Profinite.padicAlgClRingObj ℓ) g).obj M)) →
          Function.Bijective (β.app M)

end Langlands.Ngo.Support
