import Langlands.Endoscopy.MW.KCentre
import Langlands.Endoscopy.MW.CentreGalois

/-! # Galois equivariance of the common twisted centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace
variable (K : KSpace) (i : K.family.Index) (p : ComponentPin (K.family.component i))

/-- The action computed by correcting the Galois maps in this pinning. -/
def CentreAction (A : Gamma →* Equiv.Perm (K.Centre i p)) : Prop :=
  CentralFibre.ActsOnCentre p.toSplitPinning (K.θ i) A

end KSpace

/-- The frame identifications of twisted centres are Galois equivariant and
identify the fixed points, even for two different pinnings of one component. -/
def KCentreGaloisStatement : Prop :=
  ∀ (K : KSpace) (i : K.family.Index) (p : ComponentPin (K.family.component i)),
    (∃! A, K.CentreAction i p A) ∧
    ∀ (j : K.family.Index) (q : ComponentPin (K.family.component j))
      (A : Gamma →* Equiv.Perm (K.Centre i p)) (B : Gamma →* Equiv.Perm (K.Centre j q))
      (c : K.Centre j q ≃ K.Centre i p),
      K.CentreAction i p A → K.CentreAction j q B → K.CarriesCentre i j p q c →
        (∀ σ x, c (B σ x) = A σ (c x)) ∧
        ∃ e : {x // ∀ σ, B σ x = x} ≃ {y // ∀ σ, A σ y = y}, ∀ x, (e x).val = c x.val

end Langlands.Endoscopy.MW
