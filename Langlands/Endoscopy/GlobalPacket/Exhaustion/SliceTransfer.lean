import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicModels
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceMatches
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticProducts
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperProducts

/-! # Transfer on separated tests before Hilbert completion -/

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
open Langlands.HarmonicAnalysis Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter FibreComparison
universe a b e v p r g d w m n
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

section
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}

/-- The local character table for a displayed product, extended by zero
at finite places never used in the product. -/
def LocalModels.values (L : LocalModels.{r,w} X S₀ U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    (S : Finset (FinitePlace F)) {σ : HeckeData.Symmetries F X.G}
    (u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i))
    (z : ∀ p ∈ S, SchwartzBruhat (PlaceGroupPoints F X.G (.inr p))) : ∀ i, I i → ℂ
  | .inl i, a => operatorTrace ((L.arch i a).act (N.localMeasure (.inl i)) (u i).val)
  | .inr p, a => if hp : p ∈ S then
      Character.distribution (N.localMeasure (.inr p)) (L.fin p a).ρ (L.fin p a).admissible (z p hp)
    else 0
end

namespace OccurrenceModel
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {E : Type e} (B : HeckeSystem X E) (Y : B.Classes)
  {σ : HeckeData.Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
  {S₀ : Finset (FinitePlace F)} (L : LocalModels.{r,w} X S₀ O.U)
  (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
  (T : SliceFamily X σ S₀) (j : T.J)

/-- Empty proper selection and stable transfer for the original local characters. -/
def EllipticSlice : Prop :=
  let J := D.level (T.S j) (T.admissible j)
  H.EmptyProper J (J.fibre (q ∘ classOf) t c) ∧
  ∃ R : O.EllipticData.{e,v,p,r,g,d,w,m,n} B (T.S j),
  ∀ x ∈ T.W j, ∀ u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i),
    SeparatedTest N (slicePlaces (T.S j)) (T.test j x).val (sliceFactors X σ (T.S j) u (T.v j)) →
  ∀ z : ∀ p ∈ T.S j, SchwartzBruhat (PlaceGroupPoints F X.G (.inr p)),
    (∀ p hp, (z p hp).val = (T.v j p).val) →
    ∃ y, B.Matching (T.S j) (T.level j x) y ∧
      Nonempty (R.Values q c Y y (L.values N (T.S j) u z))

/-- The two actual expansions on a slice with no ambient copies, using
one component comparison and reciprocal local normalizations. -/
def ProperSlice : Prop :=
  IsEmpty O.C ∧ Single ∧
  ∃ (W₀ : Type m) (_ : Group W₀) (P : Type n) (_ : Group P)
    (L₀ : MatrixLGroup W₀) (ψ : ParameterImage L₀ P) (p₀ : FinitePlace F)
    (R : ComponentForms ψ X.D σ p₀) (hs : FinitePlaceProductStatement)
    (ha : AdjointSignStatement.{m,n,0}) (hσ : SigmaStatement) (U : Fibres R) (k : ℝ),
    Descends R hs U ∧ BalancedFactors R ∧
    ∀ x ∈ T.W j, ∃ y, B.Matching (T.S j) (T.level j x) y ∧
      ProperExpansions D q t c H B Y (T.admissible j) R hs ha hσ U k (T.level j x) y

end OccurrenceModel

/-- Deduce the operator identity on every generator from either kind of transfer. -/
def SliceTransferStatement : Prop :=
  SliceFactorsStatement → SliceBoundsStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {E : Type e} (B : HeckeSystem X E) (Y : B.Classes)
    {σ : HeckeData.Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
    {S₀ : Finset (FinitePlace F)} (L : LocalModels.{r,w} X S₀ O.U)
    (P : AdmissibleFactors.{r,w} X S₀ O.U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    (T : SliceFamily X σ S₀),
    HeckeData.Covers X.U.K → L.Completes P →
    (∀ j, O.EllipticSlice.{a,b,e,v,p,r,g,d,w,m,n} D q t c H B Y L N T j ∨
      O.ProperSlice.{a,b,e,v,p,r,g,d,w,m,n} D q t c H B Y T j) →
    O.SliceIdentity D q t c H B Y P N T

end Langlands.Endoscopy.GlobalPacket.Exhaustion
