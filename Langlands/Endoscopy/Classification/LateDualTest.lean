import Langlands.Endoscopy.Classification.LocalAubert
import Langlands.Endoscopy.Classification.LateAssembly

/-! # An auxiliary test against induction from the Siegel Levi -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.GlobalPacket

namespace Langlands.Endoscopy.Classification
universe u v w i g r o m p

namespace AuxiliaryPlace
variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (A : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- Distinct characters on the chosen family of connected tests. Occurrences
whose restrictions coincide contribute with their full multiplicity. -/
def oldCharacter (d : A.table.Swap A.key)
    (U : Set (A.table.S.ConnectedTest (A.table.P A.key).group))
    (j : d.old.Occ) (f : U) : ℂ :=
  A.table.S.theta _ (d.old.label j) f.val.val

/-- Local inputs at a discrete swapped parameter, with a fixed away factor.
The lift is taken after duality and its Siegel restriction vanishes on the
specified source tests. -/
structure DualTest {X : Type p} {M : Type m} [Zero M] (standard : X → ℂ) (restrict : X → M) where
  swap : A.table.Swap A.key
  occurrences : swap.old.Occ ≃ A.packet.Occ
  J : A.table.Duality
  U : Set (A.table.S.ConnectedTest (A.table.P A.key).group)
  independent : LinearIndependent ℂ (fun t : Set.range (A.oldCharacter swap U) => t.val)
  dual : U → A.table.S.Test (A.table.P A.key).group
  lift : A.table.S.Test (A.table.P A.key).group → X
  constantTerm : ∀ f, restrict (lift (dual f)) = 0
  involution : ∀ j f, J.virtual (A.table.P A.key) 0 (swap.old.label j) (dual f) =
    A.oldCharacter swap U j f
  scale : ℂ
  nonzero : scale ≠ 0
  product : ∀ f, standard (lift (dual f)) = scale *
    ∑ j, J.virtual (A.table.P A.key) 0 (swap.old.label j) (dual f)

end AuxiliaryPlace

/-- A local duality criterion for noninduction in the one-block case. -/
def LateDualTestStatement : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (A : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N) {X : Type p} {M : Type m}
    [AddCommGroup M] [Module ℂ M] (standard : X → ℂ) (restrict : X → M),
    A.Conditions → A.DualTest standard restrict →
      ∃ f, restrict f = 0 ∧ standard f ≠ 0 ∧ ∀ μ : M →ₗ[ℂ] ℂ, standard f ≠ μ (restrict f)

end Langlands.Endoscopy.Classification
