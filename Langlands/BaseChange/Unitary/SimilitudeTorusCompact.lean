import Langlands.AlgebraicGeometry.PointTopology.AffineMapProofs
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizerCompact
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.Torus.CommonFiniteGaloisSplitting
import Langlands.GroupScheme.Torus.SplitPointTopology

/-! # Largest compact open subgroups of local torus points -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- Coefficient change along a closed embedding is closed on affine group points. -/
theorem isClosedEmbedding_affinePointMap {R : CommRingCat} (G : GroupScheme (Spec R))
    [IsAffine G.X.left] {A D : CommAlgCat R} [TopologicalSpace A] [TopologicalSpace D]
    (f : A ⟶ D) (hf : IsClosedEmbedding f) : IsClosedEmbedding (G.affinePointMap f) := by
  apply IsClosedEmbedding.of_comp (G.affinePointsAlgebraHomeomorph D).isEmbedding
  have h := (AlgPoint.isClosedEmbedding_mapCoefficients (A := AffineCoordinateRing R G.X)
    f.hom hf).comp (G.affinePointsAlgebraHomeomorph A).isClosedEmbedding
  convert h using 1
  funext p
  ext a
  exact (G.affinePointsAlgebraHomeomorph_apply D _ a).trans
    ((G.affinePointEvaluation_map f p a).trans
      (congrArg f (G.affinePointsAlgebraHomeomorph_apply A p a).symm))

private local instance pointsTopology {K L : Type} [Field K] [Field L] [Algebra K L]
    [TopologicalSpace L] (T : GroupScheme (Spec (CommRingCat.of K))) :
    TopologicalSpace (T.affinePoints (CommAlgCat.of K L)) :=
  T.affinePointsTopologicalSpace (CommAlgCat.of K L)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem largestCompact_split {E : Type} [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] (hE : HasLargestCompactOpenSubgroup Eˣ)
    {T : GroupScheme (Spec (CommRingCat.of E))} (hT : IsSplitTorus T) :
    HasLargestCompactOpenSubgroup (T.affinePoints (CommAlgCat.of E E)) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let := Fintype.ofFinite I
  let c := splitTorus.affinePointsHomeomorph I (CommRingCat.of E) (CommAlgCat.of E E)
  have h : HasLargestCompactOpenSubgroup (I → Eˣ) :=
    HasLargestCompactOpenSubgroup.pi (fun _ => hE)
  exact (h.of_isClosedEmbedding c.toMonoidHom c.toHomeomorph.isClosedEmbedding).of_isClosedEmbedding
    (T.affinePointsTarget e.hom (CommAlgCat.of E E))
    (affinePointsIsoHomeomorph e (CommAlgCat.of E E)).isClosedEmbedding

set_option maxHeartbeats 450000 in
/-- The points of a torus over a nonarchimedean local field have a largest
compact open subgroup, by closed embedding into split torus points. -/
theorem largestCompact_torusPoints {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] (hT : IsTorus T) :
    HasLargestCompactOpenSubgroup (T.affinePoints (CommAlgCat.of F F)) := by
  let d := hT.commonFiniteGaloisSplitting hT
  let E := d.carrier
  let : TopologicalSpace E := moduleTopology F E
  let : IsModuleTopology F E := ⟨rfl⟩
  let : IsTopologicalRing E := IsModuleTopology.isTopologicalRing F E
  let : T2Space E := (finiteAlgebraTopology F E).1
  have hE := HasLargestCompactOpenSubgroup.finiteAlgebraUnits F E
  have hs := largestCompact_split (E := E) hE d.split_left
  let c := affinePointsBaseChangeContinuousMulEquiv F E E T
  have h := hs.of_isClosedEmbedding c.toMonoidHom c.toHomeomorph.isClosedEmbedding
  let f : F →ₗ[F] E := (Algebra.ofId F E).toLinearMap
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have hleft : Function.LeftInverse r f := LinearMap.congr_fun hr
  have hf : IsClosedEmbedding f := hleft.isClosedEmbedding
    (IsModuleTopology.continuous_of_linearMap r) (IsModuleTopology.continuous_of_linearMap f)
  exact h.of_isClosedEmbedding (T.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F E)))
    (isClosedEmbedding_affinePointMap T _ hf)

end Langlands.BaseChange.Unitary
