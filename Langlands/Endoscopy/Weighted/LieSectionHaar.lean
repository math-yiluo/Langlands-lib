import Langlands.Endoscopy.Weighted.TorusPositiveProof
import Langlands.Endoscopy.Weighted.LieSectionClasses
import Langlands.Ngo.LieOrbital

/-! # The model and torus measures in section coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open Filter MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.LieSection
open StableOrbit TwistedConjugacy GeometricLie RationalLie ActionOrbital

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Torus
variable {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom]
local notation "T" => (rationalPoints J.toGrp)
local instance : TopologicalSpace T := rationalPointTopology F J.X
local instance : MeasurableSpace T := borel _
local instance : BorelSpace T := ⟨rfl⟩
local instance : IsTopologicalGroup T := rationalPoint_isTopologicalGroup F J.toGrp

/-- Every topological group automorphism preserves the mass of the positive
subgroup of a torus, hence preserves every Haar measure. -/
theorem automorphism (hJ : IsTorus J.toGrp) (dt : Measure T) [dt.IsHaarMeasure] (a : T ≃ₜ* T) :
    dt.map a = dt := by
  let : T2Space T := rationalPoint_t2Space F J.toGrp
  let : LocallyCompactSpace T := rationalPoint_locallyCompactSpace F J.toGrp
  let : SecondCountableTopology T := rationalPoint_secondCountableTopology F J.toGrp
  let P := torusPositive J hJ
  have ho : IsOpen (P : Set T) := (torusPositive_properties J hJ).1
  have hc : IsCompact (P : Set T) := isCompact_iff_compactSpace.mpr
    (torusPositive_properties J hJ).2.1.compactSpace
  let K : PositiveCompacts T := ⟨⟨P, hc⟩, by rw [ho.interior_eq]; exact ⟨1, P.one_mem⟩⟩
  have hP : a ⁻¹' (P : Set T) = P := by
    ext x
    change Tendsto (fun n : ℕ => (a x) ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)
    have hi : IsInducing (a : T → T) := a.toHomeomorph.isInducing
    rw [Iff.comm, hi.tendsto_nhds_iff, map_one]
    simp only [Function.comp_def, map_pow]
  have ha : (dt.map a).IsHaarMeasure := a.isHaarMeasure_map dt
  have hm : dt.map a K = dt K := by
    change dt.map a (P : Set T) = dt (P : Set T)
    rw [Measure.map_apply (show Measurable (a : T → T) from a.continuous.measurable) ho.measurableSet, hP]
  rw [haarMeasure_unique (dt.map a) K, hm]
  exact (haarMeasure_unique dt K).symm

end Torus

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (V : RelativeVector M.group) (W : RelativeVector G)
    (L : Type u) [Field L] [Algebra F L] [IsGalois F L] [TopologicalSpace L]
    [IsTopologicalRing L] (h : IsInducing (algebraMap F L))

local notation "B" => (Points L G)
local notation "S" => (fixedGroup (L ≃ₐ[F] L) B)
local notation "R" => (rationalPoints G)
local instance : TopologicalSpace R := rationalPointTopology F G.X
local instance : MeasurableSpace R := borel _
local instance : BorelSpace R := ⟨rfl⟩
local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F G
local instance : TopologicalSpace B := G.affinePointsTopologicalSpace _
local instance : IsTopologicalGroup B := affinePointsIsTopologicalGroup G (CommAlgCat.of F L)
local instance : MeasurableSpace S := borel _
local instance : BorelSpace S := ⟨rfl⟩

omit [IsAffineHom G.X.hom] in
theorem model :
    let e : R ≃ₜ* S := GaloisPoint.rationalFixedHomeomorph F L G h
    (groupHaar M).map e = lieGroupHaar M L h := by
  intro e
  have ha : ((groupHaar M).map e).IsHaarMeasure := e.isHaarMeasure_map _
  symm
  apply (lieGroupHaar_eq_iff M L h ((groupHaar M).map e)).2
  have he : e ⁻¹' (lieIntegralSubgroup M L h : Set S) = (M.integralPoints : Set R) :=
    Set.ext (M.mem_fixedIntegral L h)
  rw [Measure.map_apply (show Measurable (e : R → S) from e.continuous.measurable)
    (lieIntegralSubgroup M L h).isOpen.measurableSet, he, groupHaar_self]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsGalois F L] [TopologicalSpace L] [IsTopologicalRing L] in
theorem unit (coord : LieSectionCoordinatesStatement.{u}) (z : Space G) :
    unitTest (lattice M) z = unitTest (lieUnitSet M V W L) (chart W L (extend L G z).val) := by
  classical
  rw [chart_extend]
  change _ = unitTest _ (sectionProjection L F ≫ lieSectionEquiv W z)
  rw [lieUnitTest_apply]
  have hz : lieSectionEquiv W z ∈ M.integralLiePoints V W ↔ z ∈ lattice M :=
    (coord.2 _ _ _ M V W).2 z
  simp only [unitTest, Set.indicator_apply, hz]

end Langlands.Endoscopy.Weighted.LieSection
