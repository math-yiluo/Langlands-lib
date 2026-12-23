import Langlands.Stabilization.StandardModel.TwistedBalance
import Langlands.Stabilization.StandardModel.OuterStabilizer
import Langlands.Stabilization.Global.HeckeFibre
import Langlands.Stabilization.Global.HeckeFamilyCount

/-! # From the ordinary Hecke comparison to the component fibres -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance

universe u i w v k r

/-- Use only the proper Levi sum on the spectral side of the regrouping.
The endoscopic regrouping uses the active matching sum, subtracts the
stable contribution and restores its predicted part. -/
def CriticalFibreStatement : Prop :=
  HeckeFibreStatement.{v,k,i,u} → HeckeCorollaryStatement.{i,u} →
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement →
  HeckeSumStatement.{i,0} → HeckeComparisonStatement.{i,0} →
  HeckeSplitStatement.{v,k,0,i} → FixedRadiusStatement.{v,0,k} →
  HeckeJointStatement.{v,0,k,0} → HeckeOrdinaryStatement.{v} → HeckeDiscreteStatement.{0} →
  HeckePartitionStatement.{0} → HeckeMultiplicityStatement.{0} →
  FibreComparisonStatement.{w,r} → SigmaApplicationStatement.{w,r} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (_res : J.Resolutions) (g : J.simple),
    let G := J.stage g
    let t := P.t φ
    let c := P.c φ
    let q := G.T.transfer.val
    ∀ {Idx : Type i} (O : HeckeSystem G.X Idx)
      (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D) (S : ℝ → O.Forms),
      O.Stabilizes I R S → Expands G.X.V (I t) (R t) (G.invariant t) →
    ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Subsingleton V] {κ : Type k} (H : HeckeLevi G.X V κ)
      [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))], H.Ordinary →
      G.D.CommonNorms → (∀ U h, (G.D.level U h).Characters G.D.reductive) →
      (∀ U h, (G.D.level U h).Full G.D.reductive) →
      ∃ C R' C'', O.Expansions I R S C R' C'' ∧ O.Specializes P q C C'' ∧
        C t = G.invariant t ∧
        ∀ (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
          (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{w,r,0})
          (h : SigmaStatement) {R₀ : Type r} [Group R₀]
          {ψ : ParameterImage (datumLGroup (J.datum g.val)) R₀}
          {p : FinitePlace F} (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p)
          (b : ℝ) (T : Fibres X),
          (∀ f : J.system.Test g.val,
            ∃ (U : Finset (FinitePlace F)) (hU : G.X.V ⊆ U) (fU : G.X.Level U) (Y : O.Tests),
              includeLevel fU = ⟨f.val, f.property.1⟩ ∧ O.Matching U fU Y ∧
              let D := G.D.level U hU
              H.AtRadius D t (I t) ∧
              H.remainder D (D.fibre (q ∘ classOf) t c) fU = (b : ℂ) *
                ∑ x : (X.terms hs ha).S, (((X.terms hs ha).sign x : ℤ) : ℂ) *
                  spectral (T.weyl x) (fun j => T.op x j f) ∧
              (∑ e ∈ O.active U, O.iota e * O.contribution P q C'' φ e (Y e)) -
                stable J φ g.val f + M g f = (b : ℂ) *
                ∑ x : (X.terms hs ha).S, (((X.terms hs ha).sign x : ℤ) : ℂ) *
                  endoscopic h.constants X.barred.group (T.reps x) (fun s => T.endo x s f)) →
          Grouped X hs ha h (distributions J φ M g) b T ∧
          (Descends X hs T → Compared X hs ha h (distributions J φ M g) b)

end Langlands.Endoscopy.Tempered
