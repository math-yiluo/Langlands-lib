import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceProducts
import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeProfile
import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointMatches

/-! # From local traces and separated transfer identities to matching -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe a b e v p r g d w

/-- One matching lift and one separated presentation for each generator,
with the actual operator traces, including the scalar in the infinite factors. -/
def OccurrenceModel.SliceIdentity {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {E : Type e} (B : HeckeSystem X E) (Y : B.Classes)
  {σ : HeckeData.Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
  {S₀ : Finset (FinitePlace F)} (P : AdmissibleFactors.{r,w} X S₀ O.U)
  (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀)) (T : SliceFamily X σ S₀) : Prop :=
  ∀ j, ∀ x ∈ T.W j, ∃ (y : B.Tests)
    (u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i)),
    let f := sliceFactors X σ (T.S j) u (T.v j)
    B.Matching (T.S j) (T.level j x) y ∧
    SeparatedTest N (slicePlaces (T.S j)) (T.test j x).val f ∧
    Selected.weighted q c B Y (T.S j) y = projectedTrace O.C O.ε (fun s =>
      ∏ v ∈ slicePlaces (T.S j), ∑ i : (O.P v).Occ,
        (O.P v).pairing i (O.loc v s) * operatorTrace (P.op N v i (f v))) +
      Selected.proper D q t c H (T.admissible j) (T.level j x)

/-- Obtain the full matching hypotheses using the frame for the selected
rank bound and the local operators for the common table of trace values. -/
def SliceMatchesStatement : Prop :=
  SliceProductsStatement.{v,p,r,g,d,w} → SliceFactorsStatement →
  SliceOperatorsStatement.{r,w} → LocalActionStatement.{w} → LocalRangeStatement.{w} →
  SliceBoundsStatement → SliceTraceStatement.{r} → JointMatchesStatement.{0,0,a,b,e,v,p,r,g,d,w} →
  PacketValuesStatement.{v,p,r,g,d,w,0} → PureFactorsStatement.{w} → ProductTraceStatement.{w} →
  JointSpanStatement.{0,0,0,r} → SymmetricAlgebraStatement.{r,w,0} →
  HeckeLevelsStatement → HeckeKernelsStatement → SymmetricKernelsStatement →
  AdelicHeckeTestStatement → HeckePartitionStatement.{0} → HeckeDiscreteStatement.{0} →
  FixedRadiusStatement.{a,0,b} → HeckeJointStatement.{a,0,b,0} →
  HeckeOrdinaryStatement.{a} → HeckeSplitStatement.{a,b,0,e} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q),
    D.SpectralFrame → (∀ S h, (D.level S h).Characters D.reductive) →
    (∀ S h, (D.level S h).Full D.reductive) →
  ∀ {n : ℕ} {smooth : SmoothOfRelativeDimension n X.G.X.hom},
    CountedDiscreteSpectrum smooth
      (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive) →
  ∀ {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] [Subsingleton A] {κ : Type b} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))], H.Ordinary →
  ∀ (I : X.D.space →ₗ[ℂ] ℂ) (R : X.U.LevelParts X.D) (Y : X.U.ClassParts X.D)
    {E : Type e} (B : HeckeSystem X E) (Y' : B.Classes),
    ExpandsAt X.V I R → Expands X.V I R Y → B.ClassIdentity q Y Y' → B.Admissible →
  ∀ (σ : HeckeData.Symmetries F X.G) (O : OccurrenceModel.{v,p,r,g,d,w} X σ),
    HeckeData.Covers X.U.K → LocalInvolutions X.D σ X.U.K →
  ∀ {S₀ : Finset (FinitePlace F)} (P : AdmissibleFactors.{r,w} X S₀ O.U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀)) (T : SliceFamily X σ S₀),
    (∀ i : RestrictedOccurrences (P := O.P) O.U, P.Realizes i.val.occ T (O.π i)) →
    (∀ j, H.AtRadius (D.level (T.S j) (T.admissible j)) t I) →
    O.SliceIdentity D q t c H B Y' P N T →
    (∀ p ∉ S₀, ∃! i, i ∈ O.U (.inr p)) →
    (∀ p ∉ S₀, ∀ i ∈ O.U (.inr p), (O.P (.inr p)).pairing i = 1) →
    O.Matches D q t c H I B Y'

end Langlands.Endoscopy.GlobalPacket.Exhaustion
