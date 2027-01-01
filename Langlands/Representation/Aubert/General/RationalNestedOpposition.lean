import Langlands.Representation.Aubert.General.RationalFaceSurjection

/-! # Opposition for a maximal face inside a standard Levi -/

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme Group.RelativeWeylIndexing CutComplex
open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

/-- For a maximal parabolic inside the Levi at `K`, the associated label
and the lift acting on its normalized term are compatible with refinement. -/
def RationalNestedOppositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    (K : Finset (SimpleRoot i ν))
    [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom],
    let iL := Standard.leviTorusHom i ν (rootSet i ν K)
    let hiL := leviAubertTorus_isMaximalSplitTorus hG i ν hi K
    haveI := hiL.isSplitSubtorus.mono
    ∀ [Fintype (SimpleRoot iL ν)] [LinearOrder (SimpleRoot iL ν)] [Fintype (Weyl iL)]
      (J : Finset (SimpleRoot iL ν)) (_ : J.card + 1 = Fintype.card (SimpleRoot iL ν)),
      let I := innerFaceIndex hG i ν hi hν K J
      let c := canonicalCoxeterSystem hG i hi ν hν
      let d := canonicalCoxeterSystem (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
        iL hiL ν (leviAubertTorus_isGenericCocharacter hG i ν hi hν K)
      face (associatedFaceEmbedding hG i ν hi hν K) (univ \ associatedSubset d J) =
        univ \ associatedSubset c I ∧
      ∀ (n m : Group.RelativeWeyl.normalizer (torusPoints i))
        (l : Group.RelativeWeyl.normalizer (torusPoints iL)),
        QuotientGroup.mk n = longestRep c K → QuotientGroup.mk m = longestRep c I →
        QuotientGroup.mk l = longestRep d J →
        (leviRationalPointHomeomorph i ν K l.val).val * n.val * m.val⁻¹ ∈ levi i ν I

end Langlands.Aubert.General.RationalPointFamily
