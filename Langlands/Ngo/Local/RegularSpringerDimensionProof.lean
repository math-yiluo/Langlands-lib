import Langlands.Ngo.Local.RegularSpringerDimension
import Langlands.Ngo.Local.AffineSpringerOrbitProof
import Langlands.Ngo.Local.CameralPicardProof
import Langlands.Ngo.CameralComparisonProof
import Langlands.Ngo.CameralFactorizationProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.Dimension

/-! # Computing the dimension of the regular affine Springer fibre -/

universe u v
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

private def orbitPresentation {R : CommRingCat.{u}} {P M : CommAlgCat.{u} R ⥤ Type v}
    (D : IndSchemePresentation P) (e : P ≅ M) : IndSchemePresentation M where
  X := D.X
  step := D.step
  closed := D.closed
  points n A x := e.hom.app A (D.points n A x)
  injective n A := (e.app A).toEquiv.injective.comp (D.injective n A)
  natural n _ _ f x := by rw [← NatTrans.naturality_apply, D.natural]
  compatible n A x := by rw [D.compatible]
  exhaustive A x := by
    obtain ⟨n, y, hy⟩ := D.exhaustive A (e.inv.app A x)
    exact ⟨n, y, (congrArg (e.hom.app A) hy).trans ((e.app A).toEquiv.apply_symm_apply x)⟩

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Identify the regular orbit with the local Picard group and use the
cameral computation of its dimension and conductor. -/
theorem regularSpringerDimension : RegularSpringerDimensionStatement.{u} := by
  intro k K _ _ _ _ G _ p h b hb χ hχ ε hε a ha
  obtain ⟨c, hc⟩ := affineSpringerOrbit k G p h b hb χ hχ ε hε
  obtain ⟨e, -⟩ := hc K a
  have := c.comm
  have := c.smooth
  have r : DiscPicardResult p b ε a := discPicard_of_factorization p b χ ε a cameralPicard
    regularCentralizerComparison cameralComparison cameralFactorization h hb hχ hε ha
  have := r.finite p b ε a
  obtain ⟨⟨P, hP⟩, hd, hl, he⟩ := r.dimension p b ε a
  let R := orbitPresentation P e
  refine ⟨c, r.finite p b ε a, ⟨P, hP⟩, ⟨R, hP⟩, hd, ?_, ?_, hl, he⟩
  · intro D
    exact (IndSchemePresentation.dim_eq D R).trans (hd P)
  · intro D
    let i := (springerDatum p b ε a).regularInclusion
    have hi (A) : Function.Injective (i.app A) := by
      intro x y hxy
      have heq := congrArg (fun z : (affineSpringer p b ε a).toFunctor.obj A => z.val) hxy
      exact Subtype.ext heq
    exact (hd P).ge.trans (IndSchemePresentation.dim_le_of_injective R D (fun A x => i.app A x) hi
      (fun f x => NatTrans.naturality_apply i f x))

end Langlands.Ngo.Local
