import Langlands.Stabilization.Global.HeckeInduction

/-! # The preliminary comparison on a simple group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u v w i
variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ}

namespace HeckeSimple
variable (G : HeckeSimple F K A N) (R : HeckeRanks F K A) (t : ℝ)

/-- The invariant and stable expansions and the total ordinary stabilization
with the trivial datum removed. The remaining data are proper products. -/
structure ProperSystem where
  I : G.X.D.space →ₗ[ℂ] ℂ
  L : G.X.D.space →ₗ[ℂ] ℂ
  U : G.X.U.LevelParts G.X.D
  W : G.X.U.LevelParts G.X.D
  trace : ExpandsAt G.X.V I U
  classes : Expands G.X.V I U (G.invariant t)
  stable : G.X.StableExpansion L W (G.stable t)
  E : Type i
  B : HeckeSystem G.X E
  admissible : B.Admissible
  L' : B.Forms
  U' : B.Levels
  C' : B.Classes
  expansions : ∀ e, (B.Y e).StableExpansion (L' e) (U' e) (C' e)
  total : B.Total (I - L) L'
  σ : ∀ e, HeckeData.Symmetries F (B.Y e).G
  symmetric : ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
    ∀ e, ∃ g : (B.Y e).D.space, g.val ∈ (B.Y e).D.symmetric (σ e) ∧ (B.M e).Matches f g
  product : ∀ c e (g : (B.Y e).D.space), g.val ∈ (B.Y e).D.symmetric (σ e) →
    (B.Y e).component (G.T.transfer.val ∘ (B.M e).T.transfer.val) (C' e) c g ≠ 0 →
    G.P.ProductSource R t c

/-- The ordinary trace formula on the same group at each admissible level.
The factorization input concerns nonempty inducing selections. -/
structure SpectralSystem (O : G.ProperSystem.{u,i} R t) where
  V : Type v
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finiteDim : FiniteDimensional ℝ V]
  [measurable : MeasurableSpace V]
  [borel : BorelSpace V]
  [trivial : Subsingleton V]
  κ : Type w
  [finite : Fintype κ]
  H : HeckeLevi G.X V κ
  [regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
  ordinary : H.Ordinary
  partition : G.D.Partition G.T.transfer.val
  traceClass : ∀ c f, IsTraceClass (G.D.operator G.T.transfer.val t c f)
  spectral : ∀ S h, H.AtRadius (G.D.level S h) t O.I
  proper : ∀ c S h, H.Sources G.P R (G.D.level S h) G.T.transfer.val t c

attribute [instance] SpectralSystem.normed SpectralSystem.inner SpectralSystem.finiteDim
  SpectralSystem.measurable SpectralSystem.borel SpectralSystem.trivial SpectralSystem.finite

/-- The two conclusions (3.4.8) and (3.4.9) at a single label. -/
structure Reduced (c : G.Z.U.CA G.Z.D) : Prop where
  trace : G.D.IsTrace G.T.transfer.val t c (G.X.component G.T.transfer.val (G.invariant t) c)
  levels : G.D.AtLevels G.T.transfer.val t c (G.X.component G.T.transfer.val (G.invariant t) c)
  stable : ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
    G.X.component G.T.transfer.val (G.invariant t) c f =
      G.X.component G.T.transfer.val (G.stable t) c f

end HeckeSimple

/-- The fixed-radius comparison on a simple stage. First specialize the total
proper sum at every class. Then remove both kinds of proper terms at any
label outside the simultaneous parameter image. -/
def HeckeReductionStatement : Prop :=
  HeckeBlocksStatement.{u} → HeckeInductionStatement.{u,v,w} →
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement → HeckeSumStatement.{i,0} →
  FixedRadiusStatement.{v,0,w} → HeckeJointStatement.{v,0,w,0} → HeckeOrdinaryStatement.{v} →
  HeckeDiscreteStatement.{0} → HeckeSplitStatement.{v,w,0,i} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} (G : HeckeSimple F K A N) (R : HeckeRanks F K A)
    (t : ℝ) (O : G.ProperSystem.{u,i} R t),
    O.B.ClassIdentity G.T.transfer.val (G.invariant t - G.stable t) O.C' ∧
    (R.Below N → G.P.Separates → ∀ c, ¬ G.P.Occurs t c →
      (∀ e (g : (O.B.Y e).D.space), g.val ∈ (O.B.Y e).D.symmetric (O.σ e) →
        (O.B.Y e).component (G.T.transfer.val ∘ (O.B.M e).T.transfer.val) (O.C' e) c g = 0) ∧
      (∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
        G.X.component G.T.transfer.val (G.invariant t) c f =
          G.X.component G.T.transfer.val (G.stable t) c f) ∧
      ∀ T : G.SpectralSystem.{u,v,w,i} R t O,
        (∀ S h, let J := G.D.level S h
          T.H.EmptyProper J (J.fibre (G.T.transfer.val ∘ classOf) t c)) ∧ G.Reduced t c)

end Langlands.Stabilization.Global
