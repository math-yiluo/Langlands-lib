import Langlands.Endoscopy.Classification.LocalAubertWeil

/-! # Jordan data for occurrences in a local Aubert family -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Packet Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}

/-- Bases of the weight strings, including the ones of even length. -/
structure AubertRow.Bases {R : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow R x) where
  base : (B.P x).I → R.Class
  fixed : ∀ j, R.dual (base j) = base j
  middle : ∀ j, ¬Even (B.C.arthurDim ((B.P x).block j)) → (X.weights j).middle = {base j}

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

abbrev Bases := ∀ x h c, (U.source x h c).Bases

/-- An actual occurrence of the tempered source of a row. -/
structure Entry where
  key : Key K
  bound : key.G.degree ≤ n
  cotempered : key.G.CoTempered key.ψ
  index : (U.source key bound cotempered).swap.old.Occ

namespace Entry
variable {U} (e : U.Entry)

abbrev row := U.source e.key e.bound e.cotempered
abbrev value := (B.P e.key).generatorValue (e.row.swap.old.pairing e.index)
abbrev sign := U.J.sign _ (e.row.swap.old.label e.index)
abbrev length (j : (B.P e.key).I) := B.C.arthurDim ((B.P e.key).block j)
abbrev base (A : U.Bases) := (A e.key e.bound e.cotempered).base

/-- The paired count is taken on one half of the paired summands. -/
def data (A : U.Bases) : SignData U.R.Class where
  paired := ((B.P e.key).bad.bind U.R.classes).card
  rows := Finset.univ.val.map fun j => ⟨e.base A j, e.length j, e.value j⟩
  sign := e.sign

/-- The cuspidal end of a reduction, with the sign of the original representation. -/
def Terminal (A : U.Bases) : Prop := (B.P e.key).bad = 0 ∧ e.sign = 1 ∧
  ∀ b ∈ Finset.univ.image (e.base A), IsCuspidalChain e.length (e.base A) e.value b

end Entry

/-- Every nonterminal occurrence admits one of the four elementary changes of
Jordan data and sign at another occurrence in the same family. -/
def Reductions (A : U.Bases) : Prop := ∀ e : U.Entry, ¬e.Terminal A →
  ∃ f : U.Entry, (e.data A).Step (f.data A)

end AubertFamily

namespace OrdinaryBlocks
variable [IsTopologicalGroup W] {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none}
    {ν : WeilNorm W} {M : B.OrdinaryBlocks ν}

theorem Tensor.middle {b : B.C.Block} (X : M.Tensor b) (h : ¬Even (B.C.arthurDim b)) :
    X.weights.middle = {X.base} := by
  rw [WeightString.middle, dite_eq_right h]
  have he : (B.C.arthurDim b : ℤ) - 1 - 2 * (↑(B.C.arthurDim b / 2) : ℤ) = 0 := by
    rw [Nat.even_iff] at h
    omega
  change ({twistBasisEquiv (ν.halfCharacter ^
    ((B.C.arthurDim b : ℤ) - 1 - 2 * (↑(B.C.arthurDim b / 2) : ℤ))) X.base} :
        Multiset (IrreducibleBasis.{u,0} W)) = {X.base}
  rw [he, zpow_zero, twistBasisEquiv_one]
  rfl

/-- The ordinary Weil tensors supply the same bases at all lengths. -/
def bases {x : Key (W := W) none} (d : B.Swap x)
    (good : ∀ j, M.Tensor ((B.P x).block j))
    (bad : ∀ b ∈ (B.P x).bad, Nonempty (Langlands.FiniteRepresentation.Equiv
      (matrixObject (diagonalWeil (M.rep (B.C.dualConj b)) ν))
      (Langlands.FiniteRepresentation.dual (matrixObject (diagonalWeil (M.rep b) ν))))) :
    (M.row d good bad).Bases where
  base j := (good j).base
  fixed j := (good j).fixed
  middle j := (good j).middle

end OrdinaryBlocks

section Quadratic
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {q : Quadratic W}
    {B : PacketTable.{u,v,w,i,g,r,o} (some q)} {R : ECR.WeilCatalog B.C s} {x : Key (some q)}

def AubertRow.quadraticBases (d : B.Swap x) (H : ECR.WeilDecomposition R (B.P x)) :
    (AubertRow.ofQuadratic d H).Bases where
  base j := (H.good j).base
  fixed := H.fixed
  middle j := s.weilWeightString_middle _ (H.fixed j) _

end Quadratic
end Langlands.Endoscopy.Classification.PacketTable
