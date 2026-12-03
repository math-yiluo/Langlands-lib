import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGapProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakCoefficientRestriction
import Langlands.Representation.Exponents.ArbitraryParabolicTempered
import Langlands.Representation.Exponents.ContractingCocharacterUnitaryExponent

/-! # The weak Jacquet coefficient along a semistandard contracting point -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Langlands.Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean modelAffine modelTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable (q : SemistandardSpectralIndex i)
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  (a : A.toGrp ⟶ (chosenLeviModel q).scheme) (ha : IsSplitComponent a)

/-- The point map of a split component of a represented semistandard Levi,
valued in the literal Levi subgroup. -/
def literalSplitComponentHom : rationalPoints A.toGrp →* levi q :=
  (chosenLeviModel q).pointHomeomorph.toMonoidHom.comp (rationalPoints.map a)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
include ha in
/-- The literal split-component action is central. -/
theorem literalSplitComponentHom_mem_center (z : rationalPoints A.toGrp) :
    literalSplitComponentHom q a z ∈ Subgroup.center (levi q) :=
  (centerHomOfEquiv (chosenLeviModel q).pointHomeomorph
    ⟨rationalPoints.map a z, ha.isCentralSplitTorus.isCentral.map_mem_center z⟩).property

set_option hygiene false in
local notation "J" => normalizedJacquetFunctor (radical q) (levi q) (isClosed_radical q)
  (decomposition q).levi_le_normalizer

include ha

set_option maxHeartbeats 3200000 in
/-- For a tempered representation, each split-component exponent of the
literal Jacquet action is unitary exactly when the contracting point has
unitary character value. -/
theorem norm_cocharacterPoints_eq_one_iff_isUnitary_of_literalJacquet
    (rq : CocharacterPresentation hG q)
    (c : cocharacterLattice A)
    (hc : CommGroupScheme.groupHom c ≫ a ≫ (chosenLeviModel q).inclusion = rq.hom)
    (ρ : SmoothRep.{0, u, uV} ℂ (rationalPoints G))
    (htemp : IsNormalizedExponentTempered hG ρ)
    (χ : rationalPoints A.toGrp →* ℂˣ)
    (hχ : IsGeneralizedEigencharacter (((J).obj ρ).representation.comp
      (literalSplitComponentHom q a)) χ)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0)) :
    ‖(χ (CocharacterUniformizer.cocharacterPoints F A c t) : ℂ)‖ = 1 ↔
      ∀ z, ‖(χ z : ℂ)‖ = 1 := by
  let m := chosenLeviModel q
  have := hG.smooth
  obtain ⟨Q, U, qq, l, r, hp, hl, hr, hmul, hle, _, hrad⟩ :=
    exists_parabolicDatum_of_centralizer_eq hG rq.hom m.inclusion m.closed
      (m.represents.2.trans rq.levi_eq.symm)
  have eL : pointImage (l ≫ qq) = levi q := by
    rw [hle, pointImage_eq_range_carrier, m.represents.2]
  have eU : pointImage (r ≫ qq) = radical q := by
    rw [pointImage_eq_range_carrier, hrad, rq.radical_eq]
  let j := splitComponentPointsMap (l ≫ qq) a
  have he : (MulEquiv.subgroupCongr eL).toMonoidHom.comp j = literalSplitComponentHom q a := by
    apply MonoidHom.ext
    intro z
    apply Subtype.ext
    change rationalPoints.map (l ≫ qq) (rationalPoints.map a z) =
      rationalPoints.map m.inclusion (rationalPoints.map a z)
    rw [hle]
  let E := normalizedJacquetComponentCongrEquiv
    (isClosed_pointImage_comp qq r hp.isClosedSubgroup hr.1.isClosedSubgroup)
    (pointImage_le_normalizer qq l r hr)
    (isClosed_radical q) (decomposition q).levi_le_normalizer eU eL
    j (literalSplitComponentHom q a) he ρ
  have hχ' : IsNormalizedJacquetExponent qq l r hp hl hr hmul ha ρ χ :=
    (isNormalizedJacquetExponent_iff qq l r hp hl hr hmul ha ρ χ).mpr
      ((isGeneralizedEigencharacter_iff_of_equiv E χ).mpr hχ)
  obtain ⟨pres, hcone⟩ :=
    SatisfiesNormalizedExponentConeCondition.exists_presentation_mem_nonnegCone
      qq l a hp hl ha ρ (htemp.parabolic qq l a hp hl ha) r hr hmul χ hχ'
  have hc' : SubgroupFunctor.range (r ≫ qq) =
      Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ l ≫ qq) := by
    rw [hrad, hle, hc]
  exact pres.norm_cocharacterPoints_eq_one_iff_isUnitary_of_mem_nonnegCone hr c hc' χ
    hχ'.1 hcone t ht

set_option maxHeartbeats 1600000 in
/-- The weak projection of a coefficient of a tempered Jacquet action
agrees with its split-component weak projection. -/
theorem weakPart_zpowersHom_eq_literalJacquet_of_tempered
    (rq : CocharacterPresentation hG q)
    (c : cocharacterLattice A)
    (hc : CommGroupScheme.groupHom c ≫ a ≫ (chosenLeviModel q).inclusion = rq.hom)
    (ρ : SmoothRep.{0, u, uV} ℂ (rationalPoints G))
    (htemp : IsNormalizedExponentTempered hG ρ)
    (hJ : ((J).obj ρ).IsAdmissible)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (ℓ : (J).obj ρ →ₗ[ℂ] ℂ) (v : (J).obj ρ) :
    weakPart (zpowersHom (levi q)
      (literalSplitComponentHom q a (CocharacterUniformizer.cocharacterPoints F A c t)))
      (fun m => ℓ (((J).obj ρ).representation m v)) =
    weakPart (literalSplitComponentHom q a) (fun m => ℓ (((J).obj ρ).representation m v)) := by
  let m := chosenLeviModel q
  have : LocallyCompactSpace (levi q) :=
    (isClosed_rationalPoint_subgroup F q.levi m.inclusion m.represents m.closed).locallyCompactSpace
  exact weakPart_zpowersHom_eq_of_unitary_detection (literalSplitComponentHom q a)
    (literalSplitComponentHom_mem_center q a ha) ((J).obj ρ).representation hJ
    (CocharacterUniformizer.cocharacterPoints F A c t)
    (fun χ hχ => norm_cocharacterPoints_eq_one_iff_isUnitary_of_literalJacquet q a ha
      rq c hc ρ htemp χ hχ t ht) ℓ v

end Langlands.HarishChandraSchwartz.RationalSemistandard
