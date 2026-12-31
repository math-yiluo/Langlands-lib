import Langlands.AlgebraicGeometry.CondensedQbarSpecializationUnit
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.LocallyFree

/-! # Specialization of lisse coefficient modules over a strictly local scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support

/-- A transport of germs on a strictly local scheme is invertible on
every locally free coefficient module. -/
def StrictLisseTransportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R],
    let X := Spec (.of R)
    ∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
      ∀ M : Modules ℓ X, ProEtale.IsLocallyFree (coeff ℓ X) M →
        Function.Bijective (α.app M)

end Langlands.Ngo.Support
