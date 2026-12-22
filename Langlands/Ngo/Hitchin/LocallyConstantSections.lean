import Langlands.Ngo.Hitchin.NormalizedPicard
import Langlands.Ngo.Hitchin.PicardReductionCover

/-! # Finite étale sections are locally constant

Over an algebraically closed field a finite étale scheme is a finite disjoint
union of rational points. If the sections of a group `G` on the families
`Y ×_k T` are naturally the `T`-points of such a scheme, every section is
constant on each member of the open cover of `T` by the preimages of these
points. This is the form of the Deligne–Mumford property of Ngô, Lemma 4.8.4,
used for the comparison of the kernels on the stack and on classes.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Over an algebraically closed field, finite étale sections are locally
constant on every test scheme. -/
def LocallyConstantSectionsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (Y : Over (Spec (.of k)))
    (G : CommGroupScheme Y.left), FiniteEtaleSections Y G → HasLocallyConstantSections Y G

end Langlands.Ngo.Hitchin
