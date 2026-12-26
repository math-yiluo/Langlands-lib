import Langlands.Endoscopy.CoTempered.FlagMass
import Langlands.Endoscopy.CoTempered.OrderedFlagIntegral

/-! # Compact orbit mass for flag integrals from order comparisons -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  {M M' P P' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [IsAffine M'.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M' ⟶ P'}
  {a : A.toGrp ⟶ M} {a' : A'.toGrp ⟶ M'}
  (r : ParabolicRootPresentation p l a) (t : ParabolicRootPresentation p' l' a')
  {b : ℕ+} {k : ℕ}

namespace FlagCompact
open OrderedSubgroupFactorization Haar QuotientIntegration

variable (C : FlagCompact G) (g : rationalPoints G) (i : M ≅ M')
  (hi : i.hom ≫ l' ≫ p' = (l ≫ p) ≫ (G.innerIso g).hom)
  (δ : Index b k → rationalCharacters M) (δ' : Index b k → rationalCharacters M')
  (hδ : ∀ j, characterRestrict i.hom (δ' j) = δ j)
  (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
  (σ : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p' l'))

local notation "u₁" => r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
local notation "u₂" => t.leviSubgroup_isGeometricUnipotentRadical_radicalHom
local notation "X₀" => series r C δ π
local notation "Y₀" => series t C δ' σ

variable (E : ((Valuations.pointLift
  (split r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  (radical_closed r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  (split t t.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  (radical_closed t t.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
  g i hi).act π.representation).Equiv σ.representation)

local notation "J₀" => change r t C g i hi δ δ' hδ π σ E
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

variable [LocallyOfFiniteType M.X.hom]
  [Mono r.data.i.hom.hom.left] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] (hG : IsConnectedReductive G)
  (admissible : π.IsAdmissible) (length : π.HasFiniteLength)
  {N : ℕ} {labels : Fin N → Coordinate b k} {s s' : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)} [Mono ρ.hom.hom]
  {r' : ParabolicRootPresentation (p' ≫ (G.innerIso g).inv) (i.hom ≫ l') a}
  (D : OrderedDiagonalBlocks r r' labels δ s s' ρ) (e : Fin k → ℝ) (step : DiagramStep labels e s s')
  (c : ℝ≥0) (hc : c ≠ 0)
  (num den : unramifiedRegularFunctions (series r C δ π).ν)
  (hd : ∃ x, den.val ((series r C δ π).χ x) ≠ 0)

local notation "U₀" => pts(r.radicalHom ≫ p)
local notation "Z₀" => (J₀).w.pullback.N
local notation "hU₀" => radical_closed r u₁
local notation "hZ₀" => (J₀).w.pullback.closed
local notation "cover₁" => radical_cover r u₁ rfl
local notation "cover₂" => radical_cover r' u₂ (change_radical r t C g i hi δ δ' hδ π σ E)
local notation "Ω₀" => QuotientSpace (U := U₀) (Z₀)
local notation "O₀" => compactOpenQuotientOrbit ((U₀).subgroupOf (Z₀))
  (compactOpenPreimage C.K (Z₀).subtype (hZ₀).isClosedEmbedding_subtypeVal)

attribute [local instance] quotientMeasurable quotientBorel

namespace Ordered

/-- Realize the flag integral with no independent measure or compatibility
inputs. The positive compact orbit mass fixes its scale. -/
def fromMass : (X₀).IntegralData (Y₀) := by
  letI : IsHaarMeasure (c • subgroupCompactOpenHaar C.K C.compact Z₀ hZ₀) :=
    IsHaarMeasure.smul (subgroupCompactOpenHaar C.K C.compact Z₀ hZ₀)
      (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  letI := sourceSubgroupHaar_rightInvariant_of_cover C.K C.compact Z₀ hZ₀ cover₂
  letI := sourceIntersectionHaar_rightInvariant_of_cover C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁
  letI := flagVolume_positive C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c hc
  letI := flagVolume_locallyFinite C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c
  exact integral r t C g i hi δ δ' hδ π σ E hG admissible length D e step
    (flagVolume C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c)
    (c • subgroupCompactOpenHaar C.K C.compact Z₀ hZ₀)
    (sourceIntersectionHaar C.K C.compact U₀ Z₀ hU₀ hZ₀)
    (flagVolume_compatible C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c hc) num den hd

local notation "I₀" => fromMass r t C g i hi δ δ' hδ π σ E hG admissible length D e step
  c hc num den hd

theorem fromMass_change : (I₀).change = J₀ := rfl

theorem fromMass_scalar (w : (I₀).Ω) :
    (I₀).scalar w = num.val w.val / den.val w.val := rfl

theorem fromMass_nonzero (w : (I₀).Ω) : den.val w.val ≠ 0 := w.property.2

theorem fromMass_chamber : RayChamber labels s s' (X₀) (I₀).Ω den := by
  let : IsHaarMeasure (c • subgroupCompactOpenHaar C.K C.compact Z₀ hZ₀) :=
    IsHaarMeasure.smul (subgroupCompactOpenHaar C.K C.compact Z₀ hZ₀)
      (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  let := sourceSubgroupHaar_rightInvariant_of_cover C.K C.compact Z₀ hZ₀ cover₂
  let := sourceIntersectionHaar_rightInvariant_of_cover C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁
  let := flagVolume_positive C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c hc
  let := flagVolume_locallyFinite C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c
  exact integral_chamber r t C g i hi δ δ' hδ π σ E hG admissible length D e step
    (flagVolume C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c)
    (c • subgroupCompactOpenHaar C.K C.compact Z₀ hZ₀)
    (sourceIntersectionHaar C.K C.compact U₀ Z₀ hU₀ hZ₀)
    (flagVolume_compatible C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c hc) num den hd

theorem fromMass_orbit (w : (I₀).Ω) : ((I₀).J w).ν (O₀) = c :=
  flagVolume_orbit C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c

/-- A direct comparison with a measure given, for instance, by coordinates
on the inversion subgroup. -/
theorem fromMass_measure (w : (I₀).Ω) (ν : Measure (Ω₀)) [ν.Regular] (hne : ν ≠ 0)
    (hinv : ∀ z : Z₀, MeasurePreserving (rightTranslate ((U₀).subgroupOf (Z₀)) z) ν ν)
    (hmass : ν (O₀) = c) : ((I₀).J w).ν = ν :=
  (eq_flagVolume C.K C.compact U₀ Z₀ hU₀ hZ₀ cover₁ cover₂ c ν hne hinv hmass).symm

end Ordered
end FlagCompact
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
