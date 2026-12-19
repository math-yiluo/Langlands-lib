import Langlands.Endoscopy.Weighted.TwistedPower
import Langlands.BaseChange.TwistedCharacter.SemidirectTopology
import Langlands.GroupScheme.Rational.ScalarExtensionTopology

/-! # Topology of the semidirect product used for twisted compactness -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology ValuativeRel
open scoped CategoryTheory.MonObj SemidirectProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
  Langlands.AlgebraicGeometry.PointTopology

universe u w

/-- The ordinary embedding into the semidirect product is closed, and the latter
has an open subgroup of topologically unipotent elements. Reaching the image of
a compact subgroup by a positive power suffices for compactness. -/
def ChartTopologyStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] [IsModuleTopology F E]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
      rationalPointTopology E (baseChanged F E G).X
    ∀ {C : Type w} [Group C] [TopologicalSpace C] [DiscreteTopology C]
      (φ : C →* MulAut (rationalPoints (baseChanged F E G))), (∀ c, Continuous (φ c)) →
      let H := rationalPoints (baseChanged F E G) ⋊[φ] C
      let i := chartInclusion E G φ
      IsTopologicalGroup H ∧ T2Space H ∧ IsClosedEmbedding i ∧
      (∃ V : OpenSubgroup H, ∀ y ∈ V, IsTopUnipotent (residueChar F) y) ∧
      ∀ (y : H) (K : Subgroup (rationalPoints G)), IsCompact (K : Set (rationalPoints G)) →
        ∀ m : ℕ, 0 < m → y ^ m ∈ K.map i → IsCompactElement y

end Langlands.Endoscopy.Weighted
