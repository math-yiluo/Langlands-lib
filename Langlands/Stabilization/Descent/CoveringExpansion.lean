import Langlands.Stabilization.Descent.DescentGerm
import Langlands.Endoscopy.SimultaneousTransfer.CompositeRows

/-! # Transfer factors in the local branch expansion of MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer Filter
open scoped Classical

namespace CoveringExpansion

variable {X B Z : Tests.{0,0}} (C : Matching.SumData.{0,0,0} X B) (A : Matching X Z)

/-- A common regular row and a finite list of matching arguments per
branch. The labels need not be distinct. -/
structure Row (D : C.Y → DescentGerm.{0}) where
  child : C.rows.regular
  parent : A.regular
  terms : C.Y → Type
  [finite : ∀ y, Fintype (terms y)]
  label : ∀ y, terms y → (C.localSource y).Index
  argument : ∀ y, terms y → (D y).X
  weight : ∀ y, terms y → ℂ

namespace Row

attribute [instance] finite

variable {C A} {D : C.Y → DescentGerm.{0}} (r : Row C A D)

/-- Local transfer before substituting the ambient orbital coordinates. -/
def localVector (y : C.Y) : (C.localSource y).Index →₀ ℂ :=
  ∑ t, Finsupp.single (r.label y t)
    (r.weight y t * ((D y).descended (r.argument y t) : ℂ))

/-- The twisted expansion with the reciprocal component index, prior to
the transfer factor comparison. -/
def globalVector (n : C.Y → ℕ) : X.Index →₀ ℂ :=
  ∑ y, ∑ t, ((n y : ℂ)⁻¹ * r.weight y t * ((D y).twisted (r.argument y t) : ℂ)) •
    C.kernel y (r.label y t)

def Coordinates (n : C.Y → ℕ) : Prop :=
  (∀ y, (C.localRows y).coeff ⟨r.child.val,r.child.property y⟩ = r.localVector y) ∧
  A.coeff r.parent = r.globalVector n

end Row

variable {C A} {D : C.Y → DescentGerm.{0}}

/-- All arguments of one branch eventually lie in any prescribed
neighborhood, even when their number varies with the row. -/
def Controlled {I : Type} (L : Filter I) (r : I → Row C A D) : Prop :=
  ∀ y, ∀ S ∈ (D y).l, ∀ᶠ i in L, ∀ t, (r i).argument y t ∈ S

end CoveringExpansion

open CoveringExpansion

/-- Transfer-factor comparison and expansion on the common regular rows
of two matching problems. -/
def CoveringExpansionStatement : Prop :=
  DescentGermStatement.{0} →
  ∀ {X B Z : Tests.{0,0}} (C : Matching.SumData.{0,0,0} X B) (A : Matching X Z)
    (D : C.Y → DescentGerm.{0}) (δ : C.Y → ℂˣ) (n : C.Y → ℕ),
    (∀ y, (D y).Law (δ y)) →
    (∀ y, ∀ᶠ x in (D y).l, (D y).b ((D y).Y x) = 0) →
    (∀ y, (C.scalar y : ℂ) = (n y : ℂ)⁻¹ * (δ y : ℂ)) →
    C.Descent →
    ∀ {I : Type} (L : Filter I) (r : I → Row C A D), Controlled L r →
      (∀ᶠ i in L, (r i).Coordinates n) →
      (∀ᶠ i in L, A.coeff (r i).parent = C.rows.coeff (r i).child) ∧
      ∀ f : X.Test, ∀ᶠ i in L,
        A.row (r i).parent f = ∑ y, (C.scalar y : ℂ) *
          (C.localRows y).row ⟨(r i).child.val,(r i).child.property y⟩ (C.down y f)

end Langlands.Stabilization.Descent
