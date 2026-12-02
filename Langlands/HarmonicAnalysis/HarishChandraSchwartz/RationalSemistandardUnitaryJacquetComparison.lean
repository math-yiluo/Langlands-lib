import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGapProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardWeakJacquetComparison
import Langlands.Representation.Classification.FiniteLengthProof

/-! # The unitary Jacquet module on a literal semistandard Levi -/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Langlands.Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

private local instance comparisonLeviAffine (q : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel q).scheme.X.hom := (chosenLeviModel q).reductive.isAffineHom

set_option hygiene false in
local notation "jacquet" q:max =>
  normalizedJacquetFunctor (radical q) (levi q) (isClosed_radical q)
    (decomposition q).levi_le_normalizer

variable (q : SemistandardSpectralIndex i)
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ (chosenLeviModel q).scheme} (ha : IsSplitComponent a)

/-- The unitary generalized weights of the split component on the ordinary
normalized Jacquet module of the literal Levi. -/
def literalUnitaryJacquetPart (ρ : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    Subrepresentation ((jacquet q).obj ρ).representation :=
  let e := (chosenLeviModel q).pointHomeomorph
  let j := e.toMonoidHom.comp (rationalPoints.map a)
  selectedWeightPart ((jacquet q).obj ρ).representation j
    (fun t => (centerHomOfEquiv e ⟨rationalPoints.map a t,
      ha.isCentralSplitTorus.isCentral.map_mem_center t⟩).property)
    (fun χ => ∀ t, ‖(χ t : ℂ)‖ = 1)

variable {Q U : GroupScheme (Spec (CommRingCat.of F))}
  (qq : Q ⟶ G) (lQ : (chosenLeviModel q).scheme ⟶ Q) (rQ : U ⟶ Q)
  (hq : IsParabolicSubgroup qq) (hlQ : IsRationalLeviSubgroup lQ)
  (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
  (hmulQ : IsIso (subgroupMultiplication lQ rQ))
  (hleQ : lQ ≫ qq = (chosenLeviModel q).inclusion)
  (eUQ : pointImage (rQ ≫ qq) = radical q)

set_option maxHeartbeats 2400000 in
/-- The selected weights in the ordinary Jacquet module agree with the
represented unitary Jacquet module after the Levi point identification. -/
def literalUnitaryJacquetPartEquiv (ρ : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    letI := leviPointTopology lQ hlQ
    Representation.Equiv ((literalUnitaryJacquetPart q ha ρ).toRepresentation.comp
      (chosenLeviModel q).pointHomeomorph.toMonoidHom)
      (leviUnitaryJacquetModule qq lQ rQ hq hlQ hrQ hmulQ ha ρ).representation := by
  let m := chosenLeviModel q
  let e := m.pointHomeomorph
  let eQ := leviPointsEquiv qq lQ hq hlQ
  let := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace qq lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup qq lQ hq hlQ
  have : LocallyCompactSpace (levi q) :=
    (isClosed_rationalPoint_subgroup F q.levi m.inclusion m.represents m.closed).locallyCompactSpace
  have eLQ : pointImage (lQ ≫ qq) = levi q := by
    rw [hleQ, pointImage_eq_range_carrier, m.represents.2]
  have he : (MulEquiv.subgroupCongr eLQ).toMonoidHom.comp eQ.toMonoidHom =
      e.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    change rationalPoints.map (lQ ≫ qq) x = rationalPoints.map m.inclusion x
    rw [hleQ]
  let E := normalizedJacquetComponentCongrEquiv
    (isClosed_pointImage_comp qq rQ hq.isClosedSubgroup hrQ.1.isClosedSubgroup)
    (pointImage_le_normalizer qq lQ rQ hrQ)
    (isClosed_radical q) (decomposition q).levi_le_normalizer eUQ eLQ
    eQ.toMonoidHom e.toMonoidHom he ρ
  let j := rationalPoints.map a
  let hj := ha.isCentralSplitTorus.isCentral.map_mem_center
  let hj' (t : rationalPoints A.toGrp) : (e.toMonoidHom.comp j) t ∈ Subgroup.center (levi q) :=
    (centerHomOfEquiv e ⟨j t, hj t⟩).property
  let normOne : (rationalPoints A.toGrp →* ℂˣ) → Prop := fun χ => ∀ t, ‖(χ t : ℂ)‖ = 1
  exact ((selectedWeightPartCompEquiv e ((jacquet q).obj ρ).isSmooth j hj hj' normOne).trans
      (selectedWeightEquiv j hj normOne E).symm).trans
    (selectedLeviJacquetEquivUnitaryNorm qq lQ rQ hq hlQ hrQ hmulQ ha ρ)

include hleQ eUQ in
/-- The literal and represented unitary Jacquet modules have the same length. -/
theorem repLength_literalUnitaryJacquetPart_eq (ρ : SmoothRep.{0, u, w} ℂ (rationalPoints G)) :
    letI := leviPointTopology lQ hlQ
    repLength (literalUnitaryJacquetPart q ha ρ).toRepresentation =
      repLength (leviUnitaryJacquetModule qq lQ rQ hq hlQ hrQ hmulQ ha ρ).representation := by
  let e := (chosenLeviModel q).pointHomeomorph
  let := leviPointTopology lQ hlQ
  calc
    _ = repLength ((literalUnitaryJacquetPart q ha ρ).toRepresentation.comp e.toMonoidHom) :=
      FiniteLengthAssembly.length_comp_surjective
        (literalUnitaryJacquetPart q ha ρ).toRepresentation e.toMonoidHom e.surjective
    _ = _ := repLength_congr (literalUnitaryJacquetPartEquiv
      q ha qq lQ rQ hq hlQ hrQ hmulQ hleQ eUQ ρ)

end Langlands.HarishChandraSchwartz.RationalSemistandard
