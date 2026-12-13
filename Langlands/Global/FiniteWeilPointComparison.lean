import Langlands.Global.AdelicWeilNormOneComparison
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.GroupScheme.AffinePointPiProducts
import Langlands.GroupScheme.AffineWeilTensorPointTopology

/-! # Finite-place points of a Weil restriction -/

open AlgebraicGeometry CategoryTheory NumberField Topology
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj FiniteExtension TensorProduct

namespace Langlands.Global.AdelicWeilRestriction

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  (v : Langlands.Global.FinitePlace k)

local notation "K" => FiniteCompletion k v
local notation "A" => L ⊗[k] K
local notation "P" => ∀ w : FinitePlacesAbove L v, FiniteCompletion L w.val

private def completedWeilCoefficients : A ≃ₐ[L] P :=
  let e := Algebra.TensorProduct.comm k L K
  let f := finiteTensorMap (L := L) v
  AlgEquiv.ofBijective
    { toRingHom := f.toRingHom.comp e.toRingHom
      commutes' := fun b => funext fun w => by
        change f (e (b ⊗ₜ[k] (1 : K))) w = algebraMap L (FiniteCompletion L w.val) b
        rw [Algebra.TensorProduct.comm_tmul, finiteTensorMap_tmul, map_one, one_mul] }
    ((completedTensorComparison k L).1 v |>.comp e.bijective)

private theorem completedWeilCoefficients_tmul (b : L) (t : K) (w : FinitePlacesAbove L v) :
    completedWeilCoefficients k L v (b ⊗ₜ[k] t) w =
      FiniteExtension.completionMap v w.val t * algebraMap L (FiniteCompletion L w.val) b := by
  change finiteTensorMap (L := L) v ((Algebra.TensorProduct.comm k L K) (b ⊗ₜ[k] t)) w = _
  rw [Algebra.TensorProduct.comm_tmul, finiteTensorMap_tmul]

private local instance tensorTopology : TopologicalSpace A :=
  TopologicalSpace.induced (completedWeilCoefficients k L v) inferInstance

variable (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => AffineWeil.groupScheme k L G

/-- Local points on the Weil restriction identify with the product of the
original group's points at the finite places over the selected place. -/
def finitePlacePointsHomeomorph :
    PlaceGroupPoints k H (.inr v) ≃ₜ* (∀ w : FinitePlacesAbove L v, PlaceGroupPoints L G (.inr w.val)) := by
  let e := completedWeilCoefficients k L v
  let eTop : A ≃ₜ P := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  let : ∀ w : FinitePlacesAbove L v, LocallyCompactSpace (FiniteCompletion L w.val) :=
    fun w => AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace L w.val
  let : LocallyCompactSpace K :=
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace k v
  let : SecondCountableTopology K := finiteCompletion_secondCountableTopology k v
  let : T2Space A := eTop.symm.t2Space
  let : LocallyCompactSpace A := eTop.locallyCompactSpace_iff.mpr inferInstance
  let : IsTopologicalRing A :=
    IsTopologicalSemiring.toIsTopologicalRing
      { toContinuousAdd := continuousAdd_induced e.toRingHom
        toContinuousMul := continuousMul_induced e.toRingHom }
  have hTensor (b : L) : Continuous (fun t : K => b ⊗ₜ[k] t) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : K => e (b ⊗ₜ[k] t))
    refine continuous_pi fun w => ?_
    simp only [e, completedWeilCoefficients_tmul]
    exact (FiniteExtension.continuous_completionMap v w.val).mul continuous_const
  let C := fun w : FinitePlacesAbove L v => CommAlgCat.of L (FiniteCompletion L w.val)
  let : TopologicalSpace ((H).affinePoints (CommAlgCat.of k K)) :=
    (H).affinePointsTopologicalSpace (CommAlgCat.of k K)
  let (w : FinitePlacesAbove L v) : TopologicalSpace (G.affinePoints (C w)) :=
    G.affinePointsTopologicalSpace (C w)
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of L A)) :=
    G.affinePointsTopologicalSpace (CommAlgCat.of L A)
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of L P)) :=
    G.affinePointsTopologicalSpace (CommAlgCat.of L P)
  let ePoints : G.affinePoints (CommAlgCat.of L A) ≃ₜ* G.affinePoints (CommAlgCat.of L P) :=
    { toMulEquiv := (G.affinePointFunctor.mapIso (CommAlgCat.isoMk e)).groupIsoToMulEquiv
      continuous_toFun := G.continuous_affinePointMap (CommAlgCat.ofHom e.toAlgHom) eTop.continuous
      continuous_invFun := G.continuous_affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom) eTop.symm.continuous }
  exact (AffineWeil.tensorPointsHomeomorph k L K G hTensor).trans
    (ePoints.trans (G.affinePointsPiHomeomorph C))

private theorem atFinitePlace_rational_eq {F : Type} [Field F] [NumberField F]
    (J : GroupScheme (Spec (CommRingCat.of F))) (p : Langlands.Global.FinitePlace F)
    (x : RationalGroupPoints F J) :
    atFinitePlace F J p (rational F J x) =
      J.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F (FiniteCompletion F p))) x := by
  change ((J.affinePointMap _).comp (J.affinePointMap _)) x = _
  rw [← GroupScheme.affinePointMap_comp]
  rfl

/-- Principal points specialize to the principal points over every place
above the selected place under the completed Weil comparison. -/
theorem finitePlacePointsHomeomorph_rational (u : RationalGroupPoints k H)
    (w : FinitePlacesAbove L v) :
    finitePlacePointsHomeomorph k L v G (atFinitePlace k H v (rational k H u)) w =
      atFinitePlace L G w.val (rational L G (rationalPointsEquiv k L G u)) := by
  rw [atFinitePlace_rational_eq, atFinitePlace_rational_eq]
  let e := completedWeilCoefficients k L v
  let p := Pi.evalAlgHom L (fun w : FinitePlacesAbove L v => FiniteCompletion L w.val) w
  let a := Algebra.ofId k K
  change G.affinePointMap (CommAlgCat.ofHom p)
      (G.affinePointMap (CommAlgCat.ofHom e.toAlgHom)
        (AffineWeil.pointsEquiv k L G K ((H).affinePointMap (CommAlgCat.ofHom a) u))) =
    G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId L (FiniteCompletion L w.val)))
      (G.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.rid k L L).toAlgHom)
        (AffineWeil.pointsEquiv k L G k u))
  rw [AffineWeil.pointsEquiv_naturality]
  simp only [← MonoidHom.comp_apply, ← GroupScheme.affinePointMap_comp]
  congr 2
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
      change e (b ⊗ₜ[k] algebraMap k K x) w = algebraMap L (FiniteCompletion L w.val) (x • b)
      dsimp only [e]
      rw [completedWeilCoefficients_tmul, Algebra.smul_def, map_mul]
      exact congrArg (· * algebraMap L (FiniteCompletion L w.val) b)
        ((AlgHom.restrictScalars k (Algebra.algHom K K (FiniteCompletion L w.val))).commutes x)
  | add z t hz ht => simp only [map_add, hz, ht]

end

end Langlands.Global.AdelicWeilRestriction
