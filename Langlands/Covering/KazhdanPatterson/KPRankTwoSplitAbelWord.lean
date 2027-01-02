import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPlaceNormalization
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitTranslationTest
import Langlands.Covering.KazhdanPatterson.KPJointAbelSum

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula KPTraceCoverData
open Langlands.Global.GeneralLinearGroupPoints
open Unramified Correspondence CompletionPadic MeasureTheory.Measure
open scoped Classical
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
variable {F : Type} [Field F] [NumberField F] {W : Type} {v : W → FinitePlace F}
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf (adelicDeterminantNormOneRational F 2) Z
local notation "T" => C_c(↥Z, ℂ)
local notation "S" => C_c(↥N, ℂ)
local notation "Letters" => List (W × Fin 3 × Bool)
local notation "D" => fun w : W => splitPlaceShifts (v w)
local notation "q" => fun w : W => (padicField (v w)).canonicalTopologicalData.residueCardinality
local notation "x" => fun w : W => (splitPlaceShifts (v w)).diagonal {0}
local notation "y" => fun w : W => (splitPlaceShifts (v w)).diagonal {1}

/-- A family of adelic tests obtained by local spherical insertions, with
left invariance at all the places used in the word. -/
structure SplitSphericalWord (ι : W → FinitePlace F) (u : Letters → S) : Prop where
  fixed : ∀ (w : W) l, ∀ k ∈ sphericalOpenSubgroup (padicField (ι w)) 1,
    ∀ g, u l ((splitPlaceShifts (ι w)).j k * g) = u l g
  insert : ∀ (w : W) (i : Fin 3) (s : Bool) l g,
    u ((w,i,s) :: l) g = (splitPlaceShifts (ι w)).insert i s (u l) g

/-- Convert the two unnormalized recurrences to a translation action. -/
theorem splitNormalize_action {k : Letters → T}
    (ht : ∀ w l (z : Z), k ((w,1,false) :: l) z =
      (q) w * k l (z * (x) w) + k l (z * (y) w))
    (hd : ∀ w s l (z : Z), k ((w,2,s) :: l) z = k l (z * ((D) w).detShift s)) :
    SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => splitNormalize F (k l) z) := by
  constructor
  · exact fun w l z => splitNormalize_trace (v w) z (ht w l z)
  · exact fun w l z => splitNormalize_det (v w) false z (hd w false l z)
  · exact fun w l z => splitNormalize_det (v w) true z (hd w true l z)

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun z : N => z ∈ Z)).t2Space
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace

theorem splitWordPeriod_normalize (r : W → ℕ) (k : Letters → T) :
    splitWordPeriod F r (fun l => splitNormalize F (k l)) = splitWordPeriod F r k := by
  funext l
  simp only [splitWordPeriod,splitPeriodization_mk,mul_one,splitNormalize_rational]

variable [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
private local instance : SecondCountableTopology (Z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (Z) := inferInstanceAs (BorelSpace {z : N // z ∈ Z})
variable [MeasurableSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  [BorelSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  {μ : Measure (↥(ordinaryDiagonal F))} [IsLocallyFiniteMeasure μ]
  {ν : Measure (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))}

theorem lineTrace_splitNormalize (hν : IsCompatible Λ μ Measure.count ν) {k : Letters → T}
    (hk : SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => splitNormalize F (k l) z))
    (h0 : splitNormalize F (k []) ∈ splitCorrelationSpan μ) : LineTrace (splitWordPeriod F q k) := by
  rw [← splitWordPeriod_normalize]
  exact lineTrace_splitWordPeriod_of_span F hν
    (fun w => Nat.zero_lt_one.trans (padicField (v w)).canonicalTopologicalData.residueCardinality_gt_one)
    (fun w => (splitPlaceShifts_degree_pos (v w)).ne') (fun w => splitPlaceShifts_degree_right (v w))
    (fun l => splitNormalize F (k l)) hk h0

local notation "K" => jordanCompact F
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : CompactSpace (K) := isCompact_iff_compactSpace.mp (isCompact_jordanCompact F)
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
variable (μA : Measure (Adeles F)) [IsAddHaarMeasure μA]
  (μK : Measure (↥(jordanCompact F))) [IsHaarMeasure μK]
  {u : List (W × Fin 3 × Bool) → C_c(↥(AdelicGL.determinantNormOne F 2), ℂ)}
local notation "B" => splitAbelTest F μA μK

private theorem smallMeasure {X : Type} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] :
    SFinite m := inferInstance

omit [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)] in
theorem SplitSphericalWord.action (h : SplitSphericalWord v u) :
    SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => splitNormalize F (B (u l)) z) := by
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  have : SigmaFinite μK := IsFiniteMeasure.toSigmaFinite μK
  have : SFinite μK := smallMeasure μK
  apply splitNormalize_action (k := fun l => B (u l)) (v := v)
  · intro w l z
    exact ((D) w).transform_trace (u := u l) (v := u ((w,1,false)::l))
      (h.fixed w l) μA μK (fun _ _ => 1) (h.insert w 1 false l)
      z (fun _ _ => rfl) (fun _ => integrable_splitAbelKernel F μA μK (u l) _ continuous_const)
  · intro w s l z
    exact ((D) w).transform_det (u := u l) (v := u ((w,2,s)::l))
      (h.fixed w l) μA μK (fun _ _ => 1) s (h.insert w 2 s l)
      z (fun _ => rfl)

/-- It suffices to factor the normalized Abel transform at the empty list. -/
theorem SplitSphericalWord.lineTrace (h : SplitSphericalWord v u)
    (hν : IsCompatible Λ μ Measure.count ν) (h0 : splitNormalize F (B (u [])) ∈ splitCorrelationSpan μ) :
    LineTrace (splitWordPeriod F q (fun l => B (u l))) :=
  lineTrace_splitNormalize (v := v) (k := fun l => B (u l)) hν (h.action μA μK) h0

end Langlands.KazhdanPatterson.RankTwoMoments
