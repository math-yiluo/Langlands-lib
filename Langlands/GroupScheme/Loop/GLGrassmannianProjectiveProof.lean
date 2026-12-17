import Langlands.GroupScheme.Loop.GLGrassmannianProjective
import Langlands.GroupScheme.Loop.LatticeProjectiveProof
import Langlands.GroupScheme.Loop.LatticeComparisonProof

/-! # Transfer of the projective lattice stages to framed GL torsors -/

open CategoryTheory Opposite

universe u

namespace Langlands.GroupScheme.Loop

lemma glGrassmannianProjectiveOfLattices (hc : LatticeComparisonStatement.{u})
    (hp : LatticeProjectiveStatement.{u}) : GLGrassmannianProjectiveStatement.{u} := by
  intro k _ r
  let R := CommRingCat.of k
  let G := GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries k))
  obtain ⟨P, hP, -⟩ := hp k r
  obtain ⟨e, he⟩ := hc R r
  refine ⟨{ X := P.X
            step := P.step
            closed := P.closed
            points := fun n A x => e A (P.points n A x)
            injective := fun n A => (e A).injective.comp (P.injective n A)
            natural := ?_
            compatible := ?_
            exhaustive := ?_ }, hP⟩
  · intro n A B f x
    apply (e B).symm.injective
    change (e B).symm (mapGrassmannian G f (e A (P.points n A x))) =
      (e B).symm (e B (P.points n B _))
    refine Eq.trans ?_ ((e B).symm_apply_apply _).symm
    refine Eq.trans ?_ (P.natural n f x)
    apply Subtype.ext
    exact (he f (e A (P.points n A x))).trans
      (congrArg (fun L : Lattice r A => Lattice.extend f.hom.toRingHom L.val)
        ((e A).symm_apply_apply (P.points n A x)))
  · intro n A x
    exact congrArg (e A) (P.compatible n A x)
  · intro A y
    obtain ⟨n, x, hx⟩ := P.exhaustive A ((e A).symm y)
    exact ⟨n, x, (congrArg (e A) hx).trans ((e A).apply_symm_apply _)⟩

/-- The affine Grassmannian of framed general linear torsors is ind-projective. -/
theorem glGrassmannianProjective : GLGrassmannianProjectiveStatement.{u} :=
  glGrassmannianProjectiveOfLattices latticeComparison latticeProjective

end Langlands.GroupScheme.Loop
