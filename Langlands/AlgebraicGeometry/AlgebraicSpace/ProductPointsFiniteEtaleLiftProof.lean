import Langlands.AlgebraicGeometry.AlgebraicSpace.ProductPointsFiniteEtaleLiftStatement
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceProductPointsSurjective

/-!
# Proof of the finite étale lift in the proof of Proposition 5.2

The local lifts of `ProductPointsLocalLift.exists_local_lift_etale` are finite étale of one
rank. They assemble to a point of the affine chart over the product of the extensions, and the
product is finite étale by `ProductPointsFiniteEtale.etale_pi`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Module
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology (ringTest ringTestMap)

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

/-- **The finite étale lift in Conrad's proof of Proposition 5.2.** -/
theorem productPointsFiniteEtaleLift : ProductPointsFiniteEtaleLiftStatement.{u} := by
  intro C _ X U a hX ha hs hU
  obtain ⟨d, hd, hlift⟩ := ProductPointsLocalLift.exists_local_lift_etale a hX ha hs
  refine ⟨d, hd, fun ι O _ _ _ _ x => ?_⟩
  choose B instR instO instC instT b u het hu using fun i => hlift (O i) (x i)
  let _ : ∀ i, CommRing (B i) := instR
  let _ : ∀ i, Algebra (O i) (B i) := instO
  let _ : ∀ i, Algebra C (B i) := instC
  have _ : ∀ i, IsScalarTower C (O i) (B i) := instT
  have _ : ∀ i, Algebra.Etale (O i) (B i) := het
  obtain ⟨u', hu'⟩ := SpaceProductPoints.exists_pi_point (B := B) u
  refine ⟨B, instR, instO, instC, instT, het, fun i => ⟨b i⟩,
    ProductPointsFiniteEtale.etale_pi b, ⟨ProductPointsDescent.piBasis b⟩, u', fun i => ?_⟩
  apply uliftYonedaEquiv.{u + 1}.symm.injective
  let x' : RingPoints C X (∀ i, B i) := uliftYonedaEquiv.{u + 1} ((schemeYoneda _).map u' ≫ a)
  change uliftYonedaEquiv.{u + 1}.symm (RingPoints.changeRing (Pi.evalAlgHom C B i) x') =
    uliftYonedaEquiv.{u + 1}.symm
      (RingPoints.changeRing (IsScalarTower.toAlgHom C (O i) (B i)) (x i))
  rw [ProductPointsLocalLift.uliftYonedaEquiv_symm_changeRing _ x',
    ProductPointsLocalLift.uliftYonedaEquiv_symm_changeRing _ (x i), Equiv.symm_apply_apply,
    ← Functor.map_comp_assoc, hu' i, hu i]

end Langlands.AlgebraicGeometry.AlgebraicSpace
