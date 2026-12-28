import Langlands.Endoscopy.Weighted.EquisingularComparison

/-! # The equisingular step in the nonstandard weighted identity -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Weighted

open Filter Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm
open Endoscopy.Weighted.Unramified

universe u v w

variable {A B : Tests.{u,v}}

/-- The diagonal germ at a semisimple class, with the ordinary expansions
on its auxiliary lifts. The set `V` restricts the regular generators. -/
structure StableGerm (E : Tower.{u,v,w} A) (V : Set A.Index) where
  near : Filter A.Index
  [finite : FiniteDimensional ℂ (LocalTests A near)]
  diagonal : Module.End ℂ (Dist A)
  germ : IsGerm A near diagonal
  lifts : ∀ n, LiftGerms (E.data n)
  expands : ∀ n, (lifts n).Expands near V diagonal
  vanishes : ∀ n, ∀ x ∈ (lifts n).points,
    ((lifts n).terms x).Vanishes ((lifts n).nearClass x)

attribute [instance] StableGerm.finite

/-- Corresponding equisingular classes. The matching of tests runs
from the second group to the first, opposite to its transpose. -/
structure ClassPair (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B) (m : Matching B A) where
  first : StableGerm E m.regular
  second : StableGerm H Set.univ
  nearby : RowsNear m second.near first.near
  detects : Detects A first.near m.regular

variable {E : Tower.{u,v,w} A} {H : Tower.{u,v,w} B} {m : Matching B A}

/-- The regular comparison is only needed near the chosen class. -/
def ClassPair.Regular (P : ClassPair E H m) (T : B.Q →ₗ[ℂ] A.Q)
    (n : E.Node) (l : H.Node) (c : ℂ) : Prop :=
  ∀ᶠ i in P.first.near, i ∈ m.regular →
    E.s n (A.eval i) = c * H.s l (T.dualMap (A.eval i))

def NonstandardEquisingularStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B)
    (m : Matching B A) (T : B.Q →ₗ[ℂ] A.Q), m.IsTransfer T →
    ∀ (P : ClassPair E H m) (n : E.Node) (l : H.Node) (c : ℂ),
      P.Regular T n l c → ∀ δ ∈ geometricAt A P.first.near,
        T.dualMap δ ∈ geometricAt B P.second.near ∧ E.s n δ = c * H.s l (T.dualMap δ)

end Langlands.Stabilization.Descent.Nonstandard.Weighted
