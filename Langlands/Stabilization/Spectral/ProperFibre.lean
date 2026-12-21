import Langlands.Stabilization.Spectral.EllipticSeparation

/-! # The proper terms on the zero-height fibre -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Spectral

universe u w z

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
  (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
  (s : Label F G D.hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

/-- The selected compression of the induced test operator with the regular-class twist.
The test supplied to this operator already includes the normalization on the slice. -/
def fibreOp {k : AdelicGroupPoints F G → ℂ} (hk : Integrable k S.measure) (i : R.Pair) :
    let E := selectedSpan ((R.terms h s L V).selected i.1)
    E →L[ℂ] E :=
  let X := R.source h i.1
  let P := R.terms h s L V
  let U := testOperator S.measure (P.ρP i.1) (P.norm_ρP i.1) (X.measurable S.measure) k hk
  summandCompression (selectedSpan (P.selected i.1))
    (U ∘L (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)

variable [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]

/-- Sum of the traces with the semistandard weight repeated according to the
size of the rational Weyl orbit of the Levi. -/
def orbitSum {k : AdelicGroupPoints F G → ℂ} (hk : Integrable k S.measure) : ℂ :=
  ∑ i : R.Pair,
    ((LeviWeyl.orbitSize (R.P i.1) : ℂ) * (arthurWeight (R.P i.1) B.θ i.2.rep : ℂ)) *
      operatorTrace (R.fibreOp h S s L V hk i)

end ProperFamily

/-- Each proper compression on the fibre is trace class. Its trace is the integral
of the corresponding frequency traces. For the full proper sum the two Weyl
weight conventions agree after grouping by orbit. -/
def ProperFibreStatement : Prop :=
  SliceInputs.{u,w,z} →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    (labels : Set (Label F G D.hsmooth)) (s : labels)
    (_ : HasEllipticSelection R h labels s L V)
    {f : AdelicGroupPoints F G → ℂ} (_ : IsRestrictedTensor D.hsmooth L V f)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hk : Integrable (fun g => B.splitTest f (g, 0)) S.measure),
    let P := R.terms h s.val L V
    let X := R.fibreOp h S s.val L V hk
    (∀ i : R.Pair, IsTraceClass (X i) ∧
      Integrable (fun p => operatorTrace ((piDisc s.val L V B P hf p).proper i)) ∧
      (∫ p, operatorTrace ((piDisc s.val L V B P hf p).proper i)) = operatorTrace (X i)) ∧
    ∀ T J, R.Realizes h T → R.Standard J →
      let t := fun p => R.mwSum h s.val L V hf p T J
      Integrable t ∧
      (∫ p, t p) = ∑ i : R.Pair, ((R.levi i.1).coefficient i.2.val : ℂ) * operatorTrace (X i) ∧
      (LeviWeylCountStatement → (∫ p, t p) = R.orbitSum h S s.val L V hk)

end Langlands.Stabilization.Spectral
