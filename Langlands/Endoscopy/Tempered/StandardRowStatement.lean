import Langlands.Endoscopy.Tempered.TableWeakStatement
import Langlands.Endoscopy.Tempered.PacketSignsStatement
import Langlands.Endoscopy.Tempered.WeakAssembly
import Langlands.Endoscopy.Tempered.WeakComponents

/-! # Standard images and the sign coordinates of a packet row -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Parameter Langlands.Endoscopy.Classification

universe u v w i g r o a d s

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a}) {I : Type d} [Fintype I]

/-- The local simple images, viewed in the catalog used for the row.
The last three equalities compare full, inducing and residual multisets. -/
structure StandardRow (L : LocalData I P.x.G.Weil) where
  block : I ↪ P.B.C.Block
  series : L.series = .mok ↔ P.x.G.kind = .unitary
  alternating : L.series = .arthur → (L.target = true ↔ P.x.G.kind = .oddSO)
  dim : ∀ j, P.B.C.dim (block j) = L.rank j
  arthur : ∀ j, P.B.C.arthurDim (block j) = 1
  good : ∀ j, P.B.C.goodType (P.B.P P.x).group (block j) ↔ L.sign j = L.target
  trace : ∀ j z, Matrix.trace ((P.B.block P.x.G P.x.field_eq (block j)).val z).val =
    Matrix.trace ((L.rep j).val z.1).val
  full : (P.B.P P.x).blocks = assemble block L.mult
  inducing : Finset.univ.val.map P.p.gl = assemble block L.gl
  residual : (P.B.P P.p.residual).blocks = assemble block L.rem

/-- Reflection of every double plane, expressed on occurrences before
passing to the central quotient. -/
def Reflects : Prop :=
  let F := (P.B.P P.x).family
  ∀ c : F.Class, Fintype.card {j // F.classOf j = c} = 2 →
    F.collapse (P.p.component P.z) c = 1

end TablePlace

/-- Relate the local standard image to the actual packet table, including
the raw representative whose projection is in the prescribed range. -/
def StandardRowStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.B.Presents P.x →
    ∀ {I : Type d} [Fintype I] (L : LocalData I P.x.G.Weil) (R : P.StandardRow L)
      (Q : L.signs.Presentation.{d,s}) (cse : Regime),
      L.signs.Pattern cse →
      (L.signs.special = true → P.p.component P.z ∈ (P.B.P P.x).family.plus) →
      (cse = .regular → P.Reflects) →
    P.x.G.Tempered P.x.ψ ∧
    (P.B.C.kind (P.B.P P.x).group = .evenO → L.signs.special = true) ∧
    (∃ ρ, aClassOf ρ = P.x.ψ.val ∧ ∀ z,
      Matrix.trace (ρ.val z).val = ∑ j, (L.mult j : ℂ) * Matrix.trace ((L.rep j).val z.1).val) ∧
    ∃ (C : L.signs.Classes (P.B.P P.x).family) (a₀ : L.signs.raw),
      (∀ j, R.block (C.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j) ∧
      Signs.InSum Q cse (Q.project a₀) ∧
      (∀ c, (P.B.P P.x).family.collapse (P.p.component P.z) c = a₀.val (C.tag c))

end Langlands.Endoscopy.Tempered
