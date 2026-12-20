import Langlands.GroupScheme.Loop.SectionSymmetry

/-! # Freeness of lattice translations on geometric affine Springer points -/

universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- Over an algebraic closure of a finite field, the stabilizer of every point
is torsion. In particular any injective lift of a torsion-free lattice acts freely. -/
def SpringerFreeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {S : Scheme.{u}} {G : GroupScheme S} {V C : Over S}
    {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
    (q : SectionSymmetry b χ ε U) {r : Spec (CommRingCat.of (PowerSeries K)) ⟶ S}
    (a : Over.mk r ⟶ C),
    let A := CommAlgCat.of K K
    let P := (q.picard (k := CommRingCat.of K) a).obj A
    let M := (SpringerDatum.specialize (k := CommRingCat.of K) b r (a ≫ ε) U).fibre.toFunctor.obj A
    let act := ((q.action (k := CommRingCat.of K) a).action A).smul
    (∀ (j : P) (z : M), act j z = z → IsOfFinOrder j) ∧
    ∀ (Λ : Type v) [Group Λ] [IsMulTorsionFree Λ] (i : Λ →* P),
      Function.Injective i → ∀ (l : Λ) (z : M), act (i l) z = z → l = 1

end Langlands.GroupScheme.Loop
