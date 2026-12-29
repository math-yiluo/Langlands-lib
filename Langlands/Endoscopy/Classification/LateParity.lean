import Langlands.Endoscopy.Classification.LateAssembly
import Langlands.Endoscopy.Parameter.ParityUniqueness

/-! # An isolated summand fixes the parity at an auxiliary place -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Parameter Parameter.LocalKind Matrix

universe u v w i g r o e
namespace AuxiliaryPlace
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- The actual matrix block of the auxiliary table at an occurrence. -/
abbrev summand (j : (P.table.P P.key).I) :=
  P.table.block P.key.G P.key.field_eq ((P.table.P P.key).block j)

/-- Spanning block inclusions in the standard image. Isomorphisms of the
irreducible matrices must be visible in the table's equivalence relation. -/
structure Spanning where
  rep : ARep nonarchimedean P.key.G.Weil P.key.G.degree
  class_eq : aClassOf rep = P.key.ψ.val
  incl : ∀ j : (P.table.P P.key).I,
    (Fin (P.table.C.dim ((P.table.P P.key).block j)) → ℂ) →ₗ[ℂ] (Fin P.key.G.degree → ℂ)
  injective : ∀ j, Function.Injective (incl j)
  intertwines : ∀ j t x, incl j (((P.summand j).val t).val *ᵥ x) =
    (rep.val t).val *ᵥ (incl j x)
  spans : ∀ x, ∃ y : ∀ j : (P.table.P P.key).I,
    Fin (P.table.C.dim ((P.table.P P.key).block j)) → ℂ, x = ∑ j, incl j (y j)
  simple : ∀ j, (matrixObject (P.summand j).val).IsIrreducible
  good : ∀ j, HasParity P.key.G.standardAction (P.summand j).val P.key.G.standardParity
  reflects : ∀ j l, Nonempty (Langlands.FiniteRepresentation.Equiv
    (matrixObject (P.summand j).val) (matrixObject (P.summand l).val)) →
    P.localization.family.iso.r j l

end AuxiliaryPlace

/-- One isolated constituent suffices even when other summands are repeated. -/
def LateParityStatement : Prop :=
  ∀ {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N), P.Spanning →
    ∀ j : s.Index, P.Isolated j → P.UniqueParity

end Langlands.Endoscopy.Classification
