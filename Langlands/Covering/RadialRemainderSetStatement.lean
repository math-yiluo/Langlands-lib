import Langlands.Covering.CentralCoverNormOneRemainder
import Langlands.Global.AdelicConstantTermSplitFinitenessStatement

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Automorphic.GroupSchemeFunctions
  Langlands.LinearAlgebra.RationalSpan
open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors
  RepresentationGrowth WeightedSiegel
/-- A rapid remainder set for a prescribed positive system, retaining a
compact right factor after the lifted radical and positive torus. -/
def RadialRemainderSetStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hred : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
    (d N : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N)),
    IsFiniteCentralCovering π → IsRationalLift π σ → 0 < N →
    let P := StandardParabolicFamily.ofMaximalSplitTorus hred i hi ν hν
    let J : StandardIndex F G P.i P.ν := ⟨∅, Set.empty_subset _⟩
    ∃ (L : CoverStandardRadicalLifts P π σ) (S : Set (E × Option P.top.val)) (K : Set E),
      IsRapidRemainderSet hG hcalc rho P L S ∧ IsCompact K ∧
      ∀ x s, (x,s) ∈ S → ∃ u, ∃ a : (positiveCentralTorusPoints P.T P.i (P.l J ≫ P.p J)).comap π,
        ∃ k ∈ K, L.lift J u * a.val * k = x

end Langlands.Covering.CentralCover
