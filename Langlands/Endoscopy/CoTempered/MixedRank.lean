import Langlands.Endoscopy.CoTempered.MixedCross
import Langlands.Endoscopy.CoTempered.MixedReplacement

/-! # The rank sign for the split of AGIKMS Lemma 7.6.2 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Packet MixedReplacement
open scoped Classical

universe u w
namespace MixedRank
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (lift : Option (QuadraticWeilLift F E))

/-- Duality on the irreducible infinitesimal constituents. -/
def dual (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) :
    IrreducibleBasis.{u,0} (weilSubgroup F E) :=
  match lift with
  | none => dualBasisEquiv b
  | some s => s.conjugateDual b

/-- Decomposition of the diagonal restriction into weight strings. The
last GL block of the Arthur family gives the distinguished string. -/
structure Diagonal {m : ℕ} {d : Fin (m + 1) → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    {W : Type w} [DecidableEq W] (M : MixedBlocks W) where
  basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F E)
  t : ℕ
  ρ : Fin t → W
  a : Fin t → ℕ
  strings : ∀ j, WeightString (dual lift) (a j)
  fixed : ∀ j, dual lift (basis (ρ j)) = basis (ρ j)
  middle : ∀ j, ¬Even (a j) → (strings j).middle = {basis (ρ j)}
  parity : ∀ j k, ρ j = ρ k → (Even (a j) ↔ Even (a k))
  blocks : ofFamily ρ a = natBlocks (M.extend M.diagonal)
  total : (∑ j, infinitesimalClasses (aClassOf (X j))) = ∑ j, (strings j).classes
  i : Fin t
  gl : (ρ i, a i) = (M.gl.1, M.gl.2.val)
  minus : infinitesimalClasses (aClassOf (X (Fin.last m))) = (strings i).classes
end MixedRank

/-- Express the quotient of the three signs in the mixed comparison by
the correction at the distinguished GL block on the diagonal. -/
def MixedRankStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) {m : ℕ} {d : Fin (m + 1) → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    {W : Type w} [DecidableEq W] (M : MixedBlocks W) (_ : MixedRank.Diagonal lift X M),
    MixedCross.sign lift X /
      (MixedCross.sign lift (d := fun j : Fin m => d j.castSucc) (fun j => X j.castSucc) *
        MixedCross.sign lift (d := fun _ : Fin 1 => d (Fin.last m)) (fun _ => X (Fin.last m))) =
      correction (natBlocks (M.extend M.diagonal)) M.gl.1 M.gl.2.val

end Langlands.Endoscopy.CoTempered
