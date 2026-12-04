import Langlands.Covering.KazhdanPatterson.RefinedCoverFirstAdjunction
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Refined covered functors as functors of the standard Levi family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

/-- Pullback along a continuous group isomorphism preserves and reflects irreducibility. -/
theorem smoothPullback_isIrreducible_iff {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) (A : SmoothRep.{0, u, v} ℂ G) :
    (SmoothRep.pullback e A).IsIrreducible ↔ A.IsIrreducible :=
  Langlands.isIrreducible_comp_continuousMulEquiv_iff A.representation e

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

section RootShapes

variable {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
  {C₀ B₀ : BlockShape r} (hC₀ : kpRootShape r I = C₀) (hB₀ : kpRootShape r K = B₀)
  (hle : leviPreimage C₀ σ ≤ leviPreimage B₀ σ)

/-- Normalized relative induction between the covered Levis of two block shapes, read on the
covered Levis of matching root subsets, is induction in the standard Levi family. -/
def kpLeviInductionIsoOfRootShapes
    (X : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (leviPreimage C₀ σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    SmoothRep.pullback (kpShapeLeviEquiv σ D K hB₀)
        ((leviNormalizedInductionFunctor.{u, v} (isClosed_coveredLevi B₀ σ D) hle
          ((kpParabolicTriple σ D hn C₀).isSemidirectDecomposition.subgroupOf_of_levi_le hle)
          (kpParabolicTriple σ D hn C₀).closed_U).obj X) ≅
      (kpLeviInduction.{u, v} σ D hn hIK).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hC₀) X) := by
  letI : TopologicalSpace σ.Extension := D.topology
  subst C₀
  subst B₀
  exact Langlands.CuspidalSupport.smoothRepPullbackReflIso _ ≪≫
    (kpLeviInduction.{u, v} σ D hn hIK).mapIso (Langlands.CuspidalSupport.smoothRepPullbackReflIso X).symm

/-- Normalized relative Jacquet restriction between the covered Levis of two block shapes, read
on the covered Levis of matching root subsets, is Jacquet restriction in the standard Levi
family. -/
def kpLeviJacquetIsoOfRootShapes
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (leviPreimage B₀ σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    SmoothRep.pullback (kpShapeLeviEquiv σ D I hC₀)
        ((leviNormalizedJacquetFunctor.{u, v} (isClosed_coveredLevi B₀ σ D) hle
          ((kpParabolicTriple σ D hn C₀).isSemidirectDecomposition.subgroupOf_of_levi_le hle)
          (kpParabolicTriple σ D hn C₀).closed_U).obj A) ≅
      (kpLeviJacquet.{u, v} σ D hn hIK).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D K hB₀) A) := by
  letI : TopologicalSpace σ.Extension := D.topology
  subst C₀
  subst B₀
  exact Langlands.CuspidalSupport.smoothRepPullbackReflIso _ ≪≫
    (kpLeviJacquet.{u, v} σ D hn hIK).mapIso (Langlands.CuspidalSupport.smoothRepPullbackReflIso A).symm

end RootShapes

section Refinement

variable (B : BlockShape r) (S : BlockRefinement B) {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
  (hC₀ : kpRootShape r I = B.flatten S) (hB₀ : kpRootShape r K = B)

/-- The induction of a refinement, read on matching standard covered Levis, is induction in the
standard Levi family. -/
def refinedCoveredInductionKPLeviIso
    (X : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (leviPreimage (B.flatten S) σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpShapeLeviEquiv σ D K hB₀)
        ((refinedCoveredInductionFunctor.{u, v} B S σ D hn).obj X) ≅
      (kpLeviInduction.{u, v} σ D hn hIK).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hC₀) X) :=
  kpLeviInductionIsoOfRootShapes σ D hn hIK hC₀ hB₀ (leviPreimage_flatten_le B S σ) X

/-- The Jacquet functor of a refinement, read on matching standard covered Levis, is Jacquet
restriction in the standard Levi family. -/
def refinedCoveredFineJacquetKPLeviIso
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (leviPreimage B σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpShapeLeviEquiv σ D I hC₀)
        ((refinedCoveredFineJacquetFunctor.{u, v} B S σ D hn).obj A) ≅
      (kpLeviJacquet.{u, v} σ D hn hIK).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D K hB₀) A) :=
  kpLeviJacquetIsoOfRootShapes σ D hn hIK hC₀ hB₀ (leviPreimage_flatten_le B S σ) A

include hB₀ in
/-- Irreducibility of the induction of a refinement is irreducibility of the corresponding
induction in the standard Levi family. -/
theorem refinedCoveredInduction_isIrreducible_iff
    (X : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (leviPreimage (B.flatten S) σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj X).IsIrreducible ↔
      ((kpLeviInduction.{u, u} σ D hn hIK).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hC₀) X)).IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let e := refinedCoveredInductionKPLeviIso σ D hn B S hIK hC₀ hB₀ X
  rw [← smoothPullback_isIrreducible_iff (kpShapeLeviEquiv σ D K hB₀)]
  exact ⟨SmoothRep.isIrreducible_of_iso e, SmoothRep.isIrreducible_of_iso e.symm⟩

end Refinement

end Langlands.KazhdanPatterson
