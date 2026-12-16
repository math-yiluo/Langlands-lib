import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralQuotient
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.SchemeActionStabilizer
import Langlands.GroupScheme.SchemeActionInvariantOpen
import Mathlib.Topology.KrullDimension

/-! # The regular open in the Lie scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))

/-- The locus defined by the dimension of the group centralizer at each
scheme point, with rank measured on the full character lattice. -/
def lieRegularSet : Set (Lie.vectorScheme G).left :=
  {x | topologicalKrullDim ((stabProj b).left.fiber x) =
    (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞)}

/-- The largest open on which the dimension condition holds. -/
def lieRegular : (Lie.vectorScheme G).left.Opens :=
  ⟨interior (lieRegularSet p b), isOpen_interior⟩

/-- Every point of the regular open has centralizer dimension equal to the rank. -/
theorem lieRegular_subset : (lieRegular p b : Set _) ⊆ lieRegularSet p b :=
  interior_subset

/-- Openness of the dimension condition identifies the open with the full locus. -/
theorem lieRegular_eq_of_isOpen (h : IsOpen (lieRegularSet p b)) :
    (lieRegular p b : Set _) = lieRegularSet p b := h.interior_eq

/-- Restrict the characteristic map to the regular open. -/
def regularCharacteristicMap (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum) :
    openSubscheme (lieRegular p b) ⟶ toralBase k p.rootDatum :=
  openSubschemeι (lieRegular p b) ≫ χ

end

/-- The regular locus of Ngô §1.2 and the codimension estimate used in §2.1. -/
def LieRegularStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
      IsOpen (lieRegularSet p b) ∧ b.IsInvariantOpen (lieRegular p b) ∧
        ∀ x : (Lie.vectorScheme G).left, x ∉ lieRegular p b →
          3 ≤ ringKrullDim ((Lie.vectorScheme G).left.presheaf.stalk x)

end Langlands.Ngo
