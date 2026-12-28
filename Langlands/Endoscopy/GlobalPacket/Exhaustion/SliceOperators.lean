import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceBounds
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceTrace
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalRange

/-! # Admissible local actions on a family of separated generators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r w

section
variable {F : Type} [Field F] [NumberField F]

/-- Local actions indexed by occurrences, with admissibility and the prescribed
fixed spaces outside an initial finite set. -/
structure AdmissibleFactors (X : HeckeStage F) (S₀ : Finset (FinitePlace F))
    {I : Place F → Type r} (U : ∀ i, Set (I i)) where
  R : ∀ i, I i → LocalAction.{w} (PlaceGroupPoints F X.G i)
  infinite : ∀ (i : NumberField.InfinitePlace F) a,
    Langlands.Archimedean.IsAdmissible (R (.inl i) a).ρ (sliceCompact X i)
  finite : ∀ (p : FinitePlace F) a (W : OpenSubgroup (PlaceGroupPoints F X.G (.inr p))),
    FiniteDimensional ℂ ((R (.inr p) a).fixed W.toSubgroup)
  spherical : ∀ p ∉ S₀, ∀ a ∈ U (.inr p), (R (.inr p) a).fixed (sliceUnits X (.inr p)) =
    Submodule.span ℂ {(R (.inr p) a).unit}
  vanishing : ∀ p ∉ S₀, ∀ a ∉ U (.inr p), (R (.inr p) a).fixed (sliceUnits X (.inr p)) = ⊥

variable {X : HeckeStage F} [LocallyOfFiniteType X.G.X.hom]
    {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}
    (P : AdmissibleFactors.{r,w} X S₀ U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    {σ : Symmetries F X.G} (A : SliceFamily X σ S₀) (j : A.J)

/-- Actual local operators at a displayed place or on a subgroup indicator. -/
abbrev AdmissibleFactors.op (i : Place F) (a : I i) := (P.R i a).act (N.localMeasure i)

/-- A generator has strong local integrals with uniformly controlled images
and the indicated infinite trace table, for every separated presentation. -/
def AdmissibleFactors.OnSlice
    (M : ∀ i a, Submodule ℂ (P.R i a).H)
    (trace : A.V j →L[ℂ] ((∀ i : NumberField.InfinitePlace F, I (.inl i)) → ℂ)) : Prop :=
  (∀ i a, FiniteDimensional ℂ (M i a)) ∧
  ∀ b ∈ A.W j, ∀ u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i),
    let f := sliceFactors X σ (A.S j) u (A.v j)
    let T := slicePlaces (A.S j)
    SeparatedTest N T (A.test j b).val f →
    (∀ i a, Integrates (N.localMeasure i) (P.R i a).ρ (f i) (P.op N i a (f i))) ∧
    (∀ i ∈ T, ∀ a y, P.op N i a (f i) y ∈ M i a) ∧
    (∀ i ∉ T, ∀ a ∈ U i, ∀ y,
      P.op N i a (f i) y = ⟪(P.R i a).unit, y⟫_ℂ • (P.R i a).unit) ∧
    (∀ i ∉ T, ∀ a ∉ U i, P.op N i a (f i) = 0) ∧
    ∀ k, trace b k = ∏ i, operatorTrace (P.op N (.inl i) (k i) (f (.inl i)))

end

/-- Local image spaces and a continuous trace table for each parameter space. -/
def SliceOperatorsStatement : Prop :=
  LocalActionStatement.{w} → LocalRangeStatement.{w} → SliceBoundsStatement →
  SliceTraceStatement.{r} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X)
    {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}
    (P : AdmissibleFactors.{r,w} X S₀ U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    {σ : Symmetries F X.G} (A : SliceFamily X σ S₀) (j : A.J),
    ∃ M trace, P.OnSlice N A j M trace

end Langlands.Endoscopy.GlobalPacket.Exhaustion
