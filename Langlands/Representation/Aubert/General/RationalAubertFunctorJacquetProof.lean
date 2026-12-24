import Langlands.Representation.Aubert.General.RationalAubertFaceAssembly
import Langlands.Representation.Aubert.General.RationalAubertExactProof
import Langlands.Representation.Aubert.General.RationalJacquetLength

/-! # The Jacquet comparison for the connected Aubert functor -/

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
universe u v
open AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing
open Langlands.AlgebraicGeometry.PointTopology

/-- The connected Aubert functor exchanges opposite normalized Jacquet functors. -/
theorem rationalAubertFunctorJacquet : RationalAubertFunctorJacquetStatement.{u,v} := by
  intro k _ _ _ _ G hG T i ν hi hν _ K _ ζ hζ
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  have hM := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  let := hM.isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  let : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
    isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
  let : Smooth (Standard.leviScheme i ν (rootSet i ν K)).X.hom := hM.smooth
  let : LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_locallyCompactSpace k _
  let : NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup _
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  -- A single lift determines the comparison on every support block.
  let := canonicalWeylFintype hG i hi ν hν
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective
    (longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  have hex := rationalAubertExact.{u,v}
  refine ⟨rationalAubertJacquetIsoOfLengths.{u,v} hG i ν hi hν K n hn ζ hζ hex ?_⟩
  -- The reverse length inequality uses the face map for the associated subset.
  exact rationalAubertFace_length.{u,v} hG i ν hi hν K ζ hζ hex
    (fun K' _ _ _ _ ζ' hζ' => rationalAubertFace_exists.{u,v} hG i ν hi hν K' ζ' hζ')

end Langlands.Aubert.General.RationalPointFamily
