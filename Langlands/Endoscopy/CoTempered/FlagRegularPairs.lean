import Langlands.Endoscopy.CoTempered.FlagRationalSource
import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts

/-! # Quotient measures and compact pictures for a rational system -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts
open GenericIntertwining Mixed Aubert.General Plancherel.StandardIntertwining QuotientIntegration
open OrderedSubgroupFactorization Haar

universe g
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) {M : Subgroup G}

attribute [local instance] domainMeasurable domainBorel pairMeasurable
local instance pairBorel (U W : Subgroup G) (g : G) :
    BorelSpace (WeylQuotient U W g) := ⟨rfl⟩

/-- The three measure properties used by the same-Levi product criterion. -/
def QuotientProperties (P Q : LeviParabolic M) (ν : Measure (WeylQuotient P.N Q.N 1)) : Prop :=
  ν ≠ 0 ∧ IsFiniteMeasureOnCompacts ν ∧
    ∀ y : Q.N, MeasurePreserving (rightTranslate ((movedRadical P.N 1).subgroupOf Q.N) y) ν ν

variable {m : LeviParabolic M → LeviParabolic M → ℝ≥0}

theorem regularPair {P Q : LeviParabolic M} (cov : CoveredPair P Q) (nz : m P Q ≠ 0) :
    QuotientProperties P Q (volumes hK m P Q) := by
  rw [volumes_eq hK m cov]
  let e := pairChart P.N Q.N
  let ν := flagVolume K hK P.N Q.N P.closed Q.closed cov.1 cov.2 (m P Q)
  let := flagVolume_positive K hK P.N Q.N P.closed Q.closed cov.1 cov.2 (m P Q) nz
  let := flagVolume_locallyFinite K hK P.N Q.N P.closed Q.closed cov.1 cov.2 (m P Q)
  have hpos : (ν.map e).IsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  have hn : ν.map e ≠ 0 := by
    intro he
    have ht := isOpen_univ.measure_ne_zero (ν.map e)
      (show (Set.univ : Set (WeylQuotient P.N Q.N 1)).Nonempty from
        ⟨Quotient.mk _ (1 : Q.N), Set.mem_univ _⟩)
    rw [he] at ht
    exact ht rfl
  refine ⟨hn,IsFiniteMeasureOnCompacts.map ν e,?_⟩
  intro y
  let L := rightTranslate (P.N.subgroupOf Q.N) y
  let R := rightTranslate ((movedRadical P.N 1).subgroupOf Q.N) y
  have h : R ∘ e = e ∘ L := by
    funext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK P.N Q.N P.closed Q.closed cov.1
  have ht : MeasurePreserving L ν ν :=
    (flagVolume_compatible K hK P.N Q.N P.closed Q.closed cov.1 cov.2 (m P Q) nz).right_invariant y
  refine ⟨R.measurable,?_⟩
  change (ν.map e).map R = ν.map e
  rw [Measure.map_map R.measurable e.measurable,h,← Measure.map_map e.measurable ht.measurable,
    ht.map_eq]

end Langlands.Endoscopy.CoTempered.MainDiagram.FlagLiftProducts

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

attribute [local instance] pairMeasurable FlagSeries.affine
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "M₀" => (P₂).D.M
local notation "Λ" => Parameters X.b k

open FlagLiftProducts
local notation "R₂" => (FlagRanks.Pair.sorted labels e pos inj).source
local notation "Z₂" => D.node hG π (R₂)
local notation "j₂" => (Z₂).l ≫ (Z₂).p
variable {m : LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℝ≥0}
  {κ : Parameters X.b k → ℂ} {S : Set (LeviParabolic H.diagram.P₂.D.M)}

attribute [local instance] pairBorel

namespace RationalSystem
variable {H} (Z : H.RationalSystem S m)
include Z

theorem regular (U : LeviParabolic M₀) (hu : U ∈ S) (W : LeviParabolic M₀) (hw : W ∈ S) :
    QuotientProperties U W (volumes C.compact m U W) := by
  apply regularPair C.compact ⟨(Z.cover U hu).1,(Z.cover W hw).2⟩
  by_cases h : U = W
  · subst W
    exact (Z.one U hu).trans_ne one_ne_zero
  exact Z.positive U hu W hw h

theorem diagonal (U : LeviParabolic M₀) (hu : U ∈ S) :
    volumes C.compact m U U Set.univ = 1 := by
  let := volumes_diagonal C.compact m U (Z.cover U hu) (Z.one U hu)
  exact measure_univ

/-- The twist chart of the initial flag works for the compact picture of
every rationally presented chamber of the same Levi. -/
theorem picture (U : LeviParabolic M₀) (hu : U ∈ S) :
    (∀ g : rationalPoints G, ∃ p ∈ U.P, ∃ k ∈ C.K, g = p * k) ∧
      U.HasFlatExtensions C.K.toSubgroup H.sourceRep := by
  obtain ⟨closed,proj,iw⟩ := (Z.presented U hu).geometry C
  let T : Series.{u,v,0} (Parameters X.b k) C.K :=
    ⟨U.toParabolic,closed,proj,C.compact,iw,(P₂).A,(P₂).rank,(P₂).ν,(P₂).continuous,(P₂).χ⟩
  exact T.sourcePicture

end RationalSystem
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
