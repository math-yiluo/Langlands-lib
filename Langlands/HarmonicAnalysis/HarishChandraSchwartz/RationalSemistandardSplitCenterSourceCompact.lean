import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitSections
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteSeriesOrbitFiniteness
import Langlands.Representation.Plancherel.RenardParahoricCompactTransport
import Langlands.Representation.Plancherel.WaldspurgerSourceNormalization
import Langlands.GroupScheme.Rational.SemistandardProperLeviRank
import Langlands.GroupScheme.Cartan.Induction
import Langlands.Geometry.Building.SpecialCompact

/-! # The norm-one part of the split centre of a semistandard Levi lies in the source compact -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open Langlands.Plancherel.WaldspurgerSourceNormalization (IsSourceCompactAt)

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} (m : LeviModel p)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} (s : T.toGrp ⟶ m.scheme)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
/-- The rational points of the split centre of a Levi model centralize the maximal split
torus: they are central in the Levi, and the torus lies in the Levi. -/
theorem map_mem_centralizerPoints (hs : IsSplitComponent s) (y : rationalPoints T.toGrp) :
    rationalPoints.map m.inclusion (rationalPoints.map s y) ∈ centralizerPoints i := by
  rw [← torusCentralizer_carrier_base]
  have h1 : rationalPoints.map s y ∈
      (torusCentralizer (semistandardLeviSplitTorus p m.represents)).carrier
        (Over.mk (𝟙 _)) := by
    intro V a t
    exact hs.isCentralSplitTorus.isCentral _ y V a (t ≫ _)
  have h2 := mem_torusCentralizer_comp _ m.inclusion h1
  rw [semistandardLeviSplitTorus_comp] at h2
  exact h2

omit [LocallyOfFiniteType G.X.hom] in
/-- **The norm-one part of the split centre lies in the source compact.** Let `K` be the
source compact at the maximal split torus (`IsSourceCompactAt`): the norm-one stabilizer of a
special vertex of an `ω`-compatible apartment. Every element of the split centre `A_M` of a
Levi model that lies in the common kernel `M¹` of its norm characters lies in `K`. -/
theorem mem_sourceCompact_of_mem_splitCenter (hs : IsSplitComponent s)
    {K : Subgroup (rationalPoints G)} (hK : IsSourceCompactAt i K) (c : levi p)
    (hc : c ∈ m.splitCenter s) (hn : c ∈ commonNormKernel m.normCharacters) :
    (c : rationalPoints G) ∈ K := by
  obtain ⟨-, hi, C, D, x, hD, -, rfl⟩ := hK
  let : Mono i.hom.hom.left := Langlands.Geometry.Building.mono_of_isMaximalSplitTorus hi
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hc
  -- the element as a point of the Levi model
  have : IsAffine m.scheme.X.left := by
    have := m.reductive.isAffineHom
    exact isAffine_of_isAffineHom m.scheme.X.hom
  let : TopologicalSpace (rationalPoints m.scheme) := rationalPointTopology F m.scheme.X
  have hn' : rationalPoints.map s y ∈
      commonNormKernel (fun ψ => (rationalNormCharacters m.scheme ψ).toMul) := by
    rw [mem_commonNormKernel] at hn ⊢
    intro ψ
    have h := hn ψ
    change (rationalNormCharacters m.scheme ψ).toMul
      (m.pointHomeomorph.symm (m.pointHomeomorph (rationalPoints.map s y))) = 1 at h
    rwa [ContinuousMulEquiv.symm_apply_apply] at h
  -- the compact subgroup `A_M ∩ M¹`, as a subgroup of `G(F)`
  let H : Subgroup (rationalPoints G) :=
    ((rationalPoints.map s).range ⊓
      commonNormKernel (fun ψ => (rationalNormCharacters m.scheme ψ).toMul)).map
        (rationalPoints.map m.inclusion)
  have hH : IsCompact (H : Set (rationalPoints G)) := by
    rw [Subgroup.coe_map]
    exact (isCompact_splitComponent_inf_commonNormKernel m.scheme s m.reductive hs).image
      (continuous_rationalPointMap F m.inclusion.hom.hom)
  -- the element comes from the centralizer `Z` of the torus
  have hcent := map_mem_centralizerPoints m s hs y
  rw [← torusCentralizer_carrier_base, ← C.isRepresentedBy.2] at hcent
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hcent
  have hzH : z ∈ H.comap (rationalPoints.map C.j) := by
    change rationalPoints.map C.j z ∈ H
    rw [rationalPoints.map_apply, hz]
    exact Subgroup.mem_map_of_mem _ ⟨⟨y, rfl⟩, hn'⟩
  have hnorm : z ∈ rationalCommonNormKernel C.Z :=
    RenardCartan.compact_comap_le_normKernel C.j C.isClosedSubgroup H hH hzH
  have hmem := Langlands.Geometry.Building.KPApartmentData.IsOmegaCompatible.map_mem_compactStabilizer
    hD hnorm x
  rw [rationalPoints.map_apply, hz] at hmem
  exact (show _ ∈ D.compactStabilizer (D.apartmentMap x) from hmem)

end Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure
