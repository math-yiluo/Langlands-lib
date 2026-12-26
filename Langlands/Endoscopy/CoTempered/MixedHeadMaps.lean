import Langlands.Endoscopy.CoTempered.MixedHeadPlaces
import Langlands.Endoscopy.CoTempered.MixedDiagonalKeys

/-! # The signed diagonal correction for the mixed head -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Packet MixedDiagonalKeys
open scoped Classical
universe u v w i t
namespace MixedHead
variable {C : ECR.Catalog.{u,v,w}} (X Y Z : ECR.Parameter.{u,v,w,i} C)
    {W : Type t} (M : MixedBlocks W) (b : W × ℕ+ × ℕ+ → C.Block)

/-- The distinguished non-tempered block. -/
def mixedBlock := b (M.rho,⟨M.n+1,by omega⟩,2)

/-- The upper occurrence is always present. The lower one requires positive length. -/
def diagonalBlock : Option (PLift (0 < M.n)) → C.Block
  | none => b (M.rho,⟨M.n+2,by omega⟩,1)
  | some h => b (M.rho,⟨M.n,h.down⟩,1)

/-- Positions of the base occurrences in the mixed and diagonal parameters. -/
structure Maps where
  P : Places X Y (fun _ : Unit => mixedBlock (C := C) M b)
  Q : Places X Z (diagonalBlock (C := C) M b)

namespace Maps
variable {X Y Z M b} (D : Maps X Y Z M b)

/-- The sign on the mixed summand after the Arthur shift. -/
def side (s : A Y.I) : ZMod 2 := (s + Y.sArthur) (D.P.added ())

/-- The old coordinates remain unchanged. Both diagonal occurrences go to
the side of the mixed summand after the Arthur shift. -/
def correct (s : A Y.I) : A Z.I := fun j =>
  Sum.elim (D.P.erase s) (fun _ => D.side s) (D.Q.idx.symm j)

/-- Distinguished generators in the correction term, extended by zero. -/
def generator (r : W) (m : ℕ+) : A Z.I :=
  if r = M.rho then
    if m.val = M.n + 2 then e (D.Q.added none)
    else if h : m.val = M.n then e (D.Q.added (some ⟨h ▸ m.pos⟩)) else 0
  else 0

/-- Compatibility of the three endoscopic splits and the two determinant tests. -/
structure Laws : Prop where
  old : ∀ j, D.P.erase (e (D.P.keep j)) = e j
  drop : D.P.erase (e (D.P.added ())) = 0
  arthur : Y.sArthur = e (D.P.added ())
  at_zero : D.correct 0 = M.correctionElement D.generator
  det : ∀ s, X.family.det (D.P.erase s) = Y.family.det s
  detDiag : ∀ s, Z.family.det (D.correct s) = Y.family.det s
  restrict : ∀ s, D.Q.erase (D.correct s) = D.P.erase s
  split : ∀ s,
    let T := Finset.univ.val.map (diagonalBlock (C := C) M b)
    let B := ({mixedBlock (C := C) M b} : Multiset C.Block)
    let v := D.P.erase s
    Y.minus (s + Y.sArthur) = X.minus v + (if D.side s = 0 then 0 else B) ∧
    Y.plus (s + Y.sArthur) = X.plus v + (if D.side s = 0 then B else 0) ∧
    Z.minus (D.correct s) = X.minus v + (if D.side s = 0 then 0 else T) ∧
    Z.plus (D.correct s) = X.plus v + (if D.side s = 0 then T else 0)

end Maps
end MixedHead
open MixedHead

/-- Realize the two component maps and the signed split for any compatible
choice of positions, including a prescribed choice on additional GL copies. -/
def MixedHeadMapsStatement : Prop :=
  MixedHeadPlacesStatement.{u,v,w,i} →
  ∀ {C : ECR.Catalog.{u,v,w}} (X Y Z : ECR.Parameter.{u,v,w,i} C)
    {W : Type t} (M : MixedBlocks W) (b : W × ℕ+ × ℕ+ → C.Block) (d : ℕ),
    (∀ z, C.arthurDim (b z) = z.2.2.val) →
    (∀ l m : ℕ+, C.dim (b (M.rho,l,m)) = d * l.val * m.val) →
    (∀ a, C.goodType Y.group a ↔ C.goodType X.group a) → Z.group = Y.group →
    C.goodType Y.group (mixedBlock (C := C) M b) →
    (∀ j, C.goodType Z.group (diagonalBlock (C := C) M b j)) →
    X.blocks = (discrete M.base).map b → Y.blocks = M.residual.map b →
    Z.blocks = (discrete M.diagonal).map b →
    Nonempty (Maps X Y Z M b) ∧ ∀ D : Maps X Y Z M b, D.Laws

#check MixedHeadMapsStatement
end Langlands.Endoscopy.CoTempered
