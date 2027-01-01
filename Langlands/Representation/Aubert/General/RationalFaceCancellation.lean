import Langlands.Representation.Aubert.General.RationalTerminalExpansion
import Langlands.Representation.Aubert.General.RationalCellWeights

/-! # Terminal cancellation on each incoming face -/

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing CutComplex
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
set_option maxHeartbeats 1600000

/-- After the orientation correction, a balanced expansion kills the
boundary of each summand in the preceding degree. -/
def RationalFaceCancellationStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (t : ℕ) (_ : t < Fintype.card (SimpleRoot i ν))
    (h ρ : Finset (SimpleRoot i ν) → ℂ) (_ : HasBalancedCellWeights hG i ν hi hν h),
    let cs := canonicalCoxeterSystem hG i hi ν hν
    (∀ I, ρ I ≠ 0) → (∀ I, I.card + 1 = Fintype.card (SimpleRoot i ν) → ρ I = 1) →
    (∀ (K : Finset (SimpleRoot i ν)) (a : SimpleRoot i ν) (_ : a ∈ K)
        (κ : Type u) [LinearOrder κ] [Fintype κ] (e : κ ↪ SimpleRoot i ν) (b : κ),
        face e ∅ = univ \ associatedSubset cs K →
        face e {b} = univ \ associatedSubset cs (K.erase a) →
        sign (univ \ K.erase a) a * ρ (K.erase a) * faceSign e {b} = ρ K) →
    ∀ (X : aubertReps.{u,v} hG) (_ : rationalFiniteRank.{u,v} hG i ν hi hν t X),
    let A := rationalCellDiagram.{u,v} hG i ν hi hν
    let m := Fintype.card (SimpleRoot i ν) - (t+1)
    let Y := (A.quotient (m+1)).obj X
    ∀ (f : (A.degree (m+1)).obj Y ⟶ X),
      IsTerminalExpansion.{u,v} hG i ν hi hν (m+1) (fun I => ρ I * h I) X f →
      ∀ s : {s : Finset (SimpleRoot i ν) // s.card = m},
        (A.inc s).app Y ≫ (A.diff m).app Y ≫ f = 0

end Langlands.Aubert.General.RationalPointFamily
