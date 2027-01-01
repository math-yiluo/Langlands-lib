import Langlands.Representation.Aubert.General.RationalTerminalCell
import Langlands.Representation.Aubert.General.RationalFiniteLengthDuality
import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # The weighted map from the whole terminal degree -/

noncomputable section
open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing FaceStage CutComplex
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

section
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)]
  [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

/-- The signed diagram of the standard family, before restriction to a rank. -/
def rationalCellDiagram : SignedQuotients.{u,u,max (u+1) v}
    (SimpleRoot i ν) (aubertReps.{u,v} hG) (RationalPoint k G.X) :=
  let C := rationalFaceFamily hG i ν hi hν
  haveI : ∀ s, CompactSpace (Induction.LeftQuotient (C.P s)) := rationalFaceFamily_compact hG i ν hi hν
  Complex.signedQuotients.{u,u,max (u+1) v} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono

variable [Mono i.hom.hom.left] [Fintype (Weyl i)]

/-- Test a map from the terminal degree on every summand using both cell
units. Weights are indexed by the retained subsets. -/
def IsTerminalExpansion (d : ℕ) (w : Finset (SimpleRoot i ν) → ℂ) (X : aubertReps.{u,v} hG)
    (f : ((rationalCellDiagram.{u,v} hG i ν hi hν).degree d).obj
      (((rationalCellDiagram.{u,v} hG i ν hi hν).quotient d).obj X) ⟶ X) : Prop :=
  let A := rationalCellDiagram.{u,v} hG i ν hi hν
  ∀ s : {s : Finset (SimpleRoot i ν) // s.card = d},
    let I := univ \ s.val
    let ζ := standardCocharacterForDuality i ν standardCocharacter hG hi hν I
    ∀ (n : Group.RelativeWeyl.normalizer (torusPoints i))
      (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) I),
      IsTerminalCellMate.{u,v} hG i ν hi hν I n hn ζ.val ζ.property d
        (by
          have hs := card_le_univ s.val
          dsimp only [I]
          rw [card_sdiff_of_subset (subset_univ s.val), card_univ, Nat.sub_sub_self hs, s.property])
        X (w I) ((A.inc s).app ((A.quotient d).obj X) ≫ f)

end

/-- For every nonzero choice of weights the prescribed summand mates
assemble to a natural epimorphism on the whole finite-length rank. -/
def RationalTerminalExpansionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (t : ℕ) (_ : t < Fintype.card (SimpleRoot i ν))
    (w : Finset (SimpleRoot i ν) → ℂ) (_ : ∀ I, w I ≠ 0),
    let j := (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
    let A := rationalCellDiagram.{u,v} hG i ν hi hν
    let d := Fintype.card (SimpleRoot i ν) - t
    ∃ f : j ⋙ A.quotient d ⋙ A.degree d ⟶ j, ∀ X : (rationalFiniteRank.{u,v} hG i ν hi hν t).FullSubcategory,
      IsTerminalExpansion.{u,v} hG i ν hi hν d w (j.obj X) (f.app X) ∧ Epi (f.app X)

end Langlands.Aubert.General.RationalPointFamily
