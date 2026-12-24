import Langlands.Endoscopy.Classification.PadicLate
import Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell

/-! # The exceptional identity subgroups for the local tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Langlands.Correspondence EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w i h o a g
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

def Index.Binary {Q : Type*} (G : Index Q) : Prop :=
  G.kind = .evenO ∧ G.degree = 2

/-- Identification at even orthogonal indices only. The discriminant
is a square exactly on the split tower. -/
def LocalGroup.OrthogonalIdentity (H : LocalGroup.{g}) :
    Index (Quadratic (localWeilGroup F)) → Prop
  | .evenO 0 _ _ => Subsingleton H.X
  | .evenO (m+1) η _ => ∃ d : F.Carrierˣ,
    (η = none ↔ ∃ t : F.Carrier, t ^ 2 = d.val) ∧
      Nonempty (points m d ≃ₜ* H.identity.toSubgroup)
  | _ => True

/-- The matrix group criterion, the classification at a packet key,
and a sufficient test for the local system. -/
def OrthogonalTestsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    (∀ d : F.Carrierˣ, (∀ m, (∀ x y : points m d, x * y = y * x) ↔ m = 0) ∧
      ((∀ t : F.Carrier, t ^ 2 ≠ d.val) → CompactSpace (points 0 d))) ∧
    ∀ (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
      (G : Index (Quadratic (localWeilGroup F))) (ψ : G.Param),
      let B := L.table G.extension
      let x := G.key ψ
      let H := B.group x
      H.OrthogonalIdentity F G →
        (H.AbelianIndexTwo ↔ G.Binary) ∧
        (G.Binary → G ≠ binaryIndex F → IsCompact (H.identity : Set H.X)) ∧
        ((¬ G.Binary → B.TemperedMembers x) →
          (∀ q : G = binaryIndex F, ∃ e : ReciprocityCandidate F, L.BinaryTransfer F e (q ▸ ψ)) →
          L.PadicTests F G ψ)

end Langlands.Endoscopy.Classification
