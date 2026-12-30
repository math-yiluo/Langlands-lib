import Langlands.Endoscopy.Classification.LateFamilies

/-! # Passing auxiliary constituents to the packet table -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Parameter Parameter.GlobalGL Parameter.LocalKind

universe u v w i g r o a e

/-- Adjoin an Arthur factor to a dimensioned generic label. -/
def Late.attach {W : Type u} [Group W] [TopologicalSpace W] (d : ℕ+)
    (x : Σ n, LClass nonarchimedean W n) : Σ n, PlusClass nonarchimedean W n :=
  ⟨x.1 * d.val, blockClass d x.2⟩

namespace AuxiliaryPlace
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)
    {I : Type a} {wild : Subgroup P.key.G.Weil}
    {D : ConjugationData (LSource nonarchimedean P.key.G.Weil)}
    {m : I → ℕ+} {sign : I → ℂ} {A : I → Type} [∀ j, Fintype (A j)] {l : ∀ j, A j → ℕ}

/-- An occurrence matching with equality of the full standard block labels. -/
structure Attachment (F : Late.Family wild D m sign A l) (parentIndex : I → s.Index) where
  injective : Function.Injective parentIndex
  slots : (P.table.P P.key).I ≃ Σ j, A j
  parent : ∀ j, P.parent j = parentIndex (slots j).1
  small : ∀ j b, l j b ≤ if k = .unitary then 1 else 2
  label : ∀ j, P.table.blockLabel P.key j =
    Late.attach (P.table.factorLength P.key j) (F.label (slots j))

end AuxiliaryPlace

/-- Generic separation yields the corresponding packet-table tests after
attaching the actual Arthur lengths. -/
def LateAttachmentStatement : Prop :=
  ∀ {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)
    {I : Type a} {wild : Subgroup P.key.G.Weil}
    {D : ConjugationData (LSource nonarchimedean P.key.G.Weil)}
    {m : I → ℕ+} {sign : I → ℂ} {A : I → Type} [∀ j, Fintype (A j)] {l : ∀ j, A j → ℕ}
    (F : Late.Family wild D m sign A l) (parentIndex : I → s.Index),
    P.Attachment F parentIndex → (∀ j, Function.Injective (fun b => F.label ⟨j,b⟩)) →
    P.TameAt wild ∧ ∀ j, F.isolated j → P.Isolated (parentIndex j)

end Langlands.Endoscopy.Classification
