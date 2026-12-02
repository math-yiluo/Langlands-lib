import Langlands.Representation.Jacquet.StandardIwahoriFixedVectorCategoryFromDecomposition
import Langlands.Representation.Jacquet.StandardIwahoriFixedVectorCategoryReduction
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionProof
import Langlands.Representation.CuspidalSupport.StandardRepresentativeFixedVectorCriterionProof

/-! # Renard VI.10.6: visibility of `K`-fixed vectors on Bernstein classes, Iwahori form

For a compact open subgroup `K` of `G(F)`, contained and normal in a compact `K₀` with the
minimal-parabolic Iwasawa factorization, and with an Iwahori decomposition along every
standard parabolic, two irreducible smooth representations with the same inertial support
both have or both lack nonzero `K`-fixed vectors.

* `standardIwahoriBernsteinFixedVectorVisibility`: the visibility, with the binders,
  hypotheses and instances of `StandardIwahoriFixedVectorBlockDecompositionStatement`.
* `standardIwahoriBernsteinFixedVectorVisibilityStatement`: the same result, as a proof of
  the packaged statement `StandardIwahoriBernsteinFixedVectorVisibilityStatement`.

Both are the conditional theorem `standardIwahoriBernsteinFixedVectorVisibility_of_decomposition`
applied to the proofs `bernsteinDecomposition` (Renard VI.7.2) and
`standardRepresentativeFixedVectorCriterion` (Renard VI.10.6, Corollary, first claim). -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.CuspidalSupport
open Langlands.BruhatTits.SpecialCompact
open scoped CategoryTheory.MonObj

universe uF uV

namespace Langlands.Jacquet

/-- Renard VI.10.6, the step of the proof of the Proposition: at a compact open subgroup `K`,
contained and normal in a compact `K₀` with `G(F) = M_∅(F) N_∅(F) K₀`, and with an Iwahori
decomposition along every standard parabolic, two irreducible smooth representations
(carrier universe `max uF uV`) with the same inertial support for the standard Bernstein
family both have or both lack nonzero `K`-fixed vectors. -/
theorem standardIwahoriBernsteinFixedVectorVisibility :
    ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
      letI : IsAffineHom G.X.hom := hG.isAffineHom
      letI : Smooth G.X.hom := hG.smooth
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
        (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S)
        (hν : IsGenericCocharacter i ν)
        (_hstandard : ∀ J ⊆ simpleRelativeRoots i ν, ∃ zeta, IsStandardCocharacter i ν J zeta)
        (K₀ : Subgroup (rationalPoints G)) (_hK₀ : IsCompact (K₀ : Set (rationalPoints G)))
        (_hIwasawa : ∀ g : rationalPoints G, ∃ m ∈ standardLeviPoints i ν ∅,
          ∃ n ∈ standardUnipotentPoints i ν ∅, ∃ k ∈ K₀, g = m * n * k)
        (K : OpenSubgroup (rationalPoints G)) (_hK : IsCompact (K : Set (rationalPoints G)))
        (_hKK₀ : K.toSubgroup ≤ K₀) (_hnormal : K₀ ≤ Subgroup.normalizer K.toSubgroup)
        (_hIwahori : ∀ J ⊆ simpleRelativeRoots i ν,
          HasIwahoriIntersectionDecomposition K.toSubgroup (standardLeviPoints i ν J)
            (standardUnipotentPoints i ν J) (standardOppositeUnipotentPoints i ν J)),
        letI : T2Space F := BruhatTits.localField_t2Space F
        letI : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
        letI : NonarchimedeanGroup (rationalPoints G) :=
          Plancherel.rationalPoints_nonarchimedeanGroup G
        bernsteinFixedVectorVisibility.{uF, uV} i ν (standardBernsteinFamily i ν hG hi hν) K :=
  standardIwahoriBernsteinFixedVectorVisibility_of_decomposition.{uF, uV}
    bernsteinDecomposition.{uF, max uF uV} standardRepresentativeFixedVectorCriterion.{uF, uV}

/-- The visibility of `K`-fixed vectors on Bernstein classes, as a proof of the packaged
statement `StandardIwahoriBernsteinFixedVectorVisibilityStatement` (whose binders and
hypotheses are those of `standardIwahoriBernsteinFixedVectorVisibility`). -/
theorem standardIwahoriBernsteinFixedVectorVisibilityStatement :
    StandardIwahoriBernsteinFixedVectorVisibilityStatement.{uF, uV} :=
  standardIwahoriBernsteinFixedVectorVisibility.{uF, uV}

end Langlands.Jacquet
