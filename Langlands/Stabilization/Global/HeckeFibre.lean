import Langlands.Stabilization.Global.HeckeSplit
import Langlands.Stabilization.Global.HeckeFiniteMultiplicity
import Langlands.Stabilization.Global.HeckeTraceClass

/-! # The main trace across admissible levels in the ordinary comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral
universe u w i v

set_option maxHeartbeats 600000 in
/-- The same discrete trace works for every admissible level. The difference
from the invariant form is given there by the regular proper Levi terms. -/
def HeckeFibreStatement : Prop :=
  HeckeCorollaryStatement.{i,v} → HeckeLevelsStatement → HeckeDescentStatement →
  HeckeTermStatement → HeckeSumStatement.{i,0} → HeckeComparisonStatement.{i,0} →
  HeckeSplitStatement.{u,w,0,i} → FixedRadiusStatement.{u,0,w} →
  HeckeJointStatement.{u,0,w,0} → HeckeOrdinaryStatement.{u} → HeckeDiscreteStatement.{0} →
  HeckePartitionStatement.{0} → HeckeMultiplicityStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] {U : CuspidalData.{v}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z K U N)
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {E : Type i} (B : HeckeSystem X E) (I : ℝ → X.D.space →ₗ[ℂ] ℂ)
    (R : ℝ → X.U.LevelParts X.D) (L : ℝ → B.Forms), B.Stabilizes I R L →
  ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] [Subsingleton A] {κ : Type w} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))], H.Ordinary →
  ∀ (D : HeckeDiscrete X), D.CommonNorms →
    (∀ S h, (D.level S h).Characters D.reductive) →
    (∀ S h, (D.level S h).Full D.reductive) →
  ∀ {d : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom},
    CountedDiscreteSpectrum hs
      (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive) →
    ∃ C R' C', B.Expansions I R L C R' C' ∧
      ∀ ξ : HeckeTransfer X.U X.D Z.U Z.D,
      let q := ξ.transfer.val
      B.Specializes P q C C' ∧ ∀ ψ : LinearParameters U N,
      let t := P.t ψ
      let c := P.c ψ
      ∃! M, D.IsTrace q t c M ∧ D.AtLevels q t c M ∧
        (∀ a : D.parts q t c, 0 < D.mult a.val ∧
          (∀ f, IsTraceClass (D.copyOp a.val f)) ∧
          ∀ σ, ∃ π, D.Realizes a.val σ π) ∧
        (∀ f : X.D.space, HasSum (fun a : D.parts q t c =>
          (D.mult a.val : ℂ) * D.character a.val f) (M f)) ∧
        (∀ S (h : X.V ⊆ S),
          let J := D.level S h
          let T := J.fibre (q ∘ classOf) t c
          H.AtRadius J t (I t) →
          H.Comparison.{u,w,0,i} J q t c (C t) (fun f => M (includeLevel f)) ∧
          ∀ f : X.Level S,
            (P.form q C ψ - M) (includeLevel f) = H.remainder J T f ∧
            ∀ g : B.Tests, B.Matching S f g →
              M (includeLevel f) + H.remainder J T f =
                ∑ e ∈ B.active S, B.iota e * B.contribution P q C' ψ e (g e)) ∧
        ((∀ S (h : X.V ⊆ S),
          let J := D.level S h
          H.AtRadius J t (I t) ∧ H.EmptyProper J (J.fibre (q ∘ classOf) t c)) →
          P.form q C ψ = M)

end Langlands.Stabilization.Global
