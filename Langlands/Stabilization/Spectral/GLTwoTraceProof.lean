import Langlands.Global.AdelicTorusCompactCover
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoTorus
import Langlands.Stabilization.Spectral.GLTwoTrace
import Langlands.Stabilization.Spectral.GLTwoSeparationProof
import Langlands.Stabilization.Spectral.CanonicalSeparationProof
import Langlands.Stabilization.Spectral.ProperTraceProof

/-! # Inversion for the single torus term of rational GL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe z

/-- A torus has compact canonical quotient. -/
theorem compactCanonicalQuotient_of_torus {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (ht : IsTorus G) : CompactSpace (CanonicalQuotient F G) := by
  have : CompactSpace (NormOneRationalQuotient F G) :=
    (hasCompactNormOneRationalCover_of_isTorus F G ht).compactSpace
  exact (canonicalNormOneQuotientHomeomorph F G hG).compactSpace

/-- The rational image of the exchange Levi identifies a split torus. -/
theorem isTorus_of_diagonal (b : GLTwoBorels) {M : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic b.D M)
    (h : parabolicLeviRationalImage ℚ X.p X.l = parabolicLeviRationalImage ℚ b.X.p b.X.l) :
    IsTorus M := by
  have hT : IsSplitTorus M := ⟨ULift.{0} (Fin 2), inferInstance,
    ⟨MeasuredGLTwo.leviIso X b.X h ≪≫ MeasuredGLTwo.diagonalIso⟩⟩
  exact hT.isTorus

private theorem singleSum {I : Type} [Fintype I] (i : I) (single : ∀ j : I, j = i)
    (w : I → ℝ) (weight : w i = 1 / 4) (t : I → ℂ) :
    (∑ j, (w j : ℂ) * t j) = (1 / 4 : ℂ) * t i := by
  rw [Finset.sum_eq_single i (fun a _ ha => (ha (single a)).elim)
    (fun hi => (hi (Finset.mem_univ _)).elim), weight]
  simp

private theorem exchangeTrace (b : GLTwoBorels) (h : ProperInputs.{0})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum b.D.hG A) (S : Slice B) (c : ℂ)
    (hsel : GLTwoSelected.{z} b h B S c) (hc : ∀ f g, B.splitTest f (g, 0) = c * f g) :
    GLTwoTraceFormula.{z} b h B S c := by
  classical
  obtain ⟨R, i, fin, hL, single, hw, weight, _⟩ := hsel
  let := fin
  have tor (l : Unit) : IsTorus (R.M l) := by
    have e : l = i.1 := Subsingleton.elim _ _
    rw [e]
    exact isTorus_of_diagonal b (R.P i.1) hL
  have compact (l : Unit) : CompactSpace (CanonicalQuotient ℚ (R.M l)) :=
    compactCanonicalQuotient_of_torus (R.P l).r.isCompatible.levi.isConnectedReductive (tor l)
  have ht (l : Unit) : CanonicalDiscreteTraceClass (R.P l).r.isCompatible.levi.isConnectedReductive := by
    let := compact l
    exact canonicalDiscreteTraceClass_of_compact
  refine ⟨R, i, fin, hL, single, hw, weight, fun l => ⟨tor l, compact l, ht l, ?_⟩, hc,
    fun hg => R.separates_of_traces h ⟨hg, ht⟩, ?_⟩
  · exact (InducingParabolic.inducingTrace (R.P l) (R.source h l).right (ht l)).2.1
  intro L V labels hd s f P Z
  have H := properTrace R h ht S L V labels hd s f
  refine ⟨H.1, H.2.1, (H.2.2.1 i).1, (H.2.2.1 i).2, ?_⟩
  have hk := H.2.2.2.choose
  have inv := H.2.2.2.choose_spec.1 i
  have mw := H.2.2.2.choose_spec.2
  have he : (fun g => B.splitTest f.val (g, 0)) = (fun g => c * f.val g) := funext (hc f.val)
  rw [← he]
  refine ⟨hk, inv.1, inv.2, ?_⟩
  intro T J hT hJ t
  have sum := mw T J hT hJ
  refine ⟨sum.1, sum.2.trans ?_⟩
  exact singleSum i single (fun a : R.Pair => (R.levi a.1).coefficient a.2.val) weight
    (fun a => operatorTrace (R.fibreOp h S s.val L.L V hk a))

/-- Use the same measured Borels for both twists and normalize the slice tests. -/
theorem glTwoTrace : GLTwoTraceStatement.{z} := by
  obtain ⟨b, h, pin, ord⟩ := glTwoSeparation.{z}
  refine ⟨b, h, exchangeTrace b h _ _ _ pin ?_, fun e => exchangeTrace b h _ _ _ (ord e) ?_⟩
  · intro f g
    rw [Datum.splitTest_zero, show centralDeterminant (Pinned.datum ℚ 2 (by decide)).θa = 2 from
      Pinned.determinant ℚ 2 (by decide)]
    simp
  · intro f g
    rw [one_mul]
    exact ordinaryDatum.splitTest_zero b.D.hG e f g

end Langlands.Stabilization.Spectral
