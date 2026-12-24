import Langlands.Endoscopy.Tempered.CriticalFibreStatement
import Langlands.Endoscopy.Tempered.CriticalRealizationStatement
import Langlands.Stabilization.StandardModel.LevelComparison
import Langlands.Stabilization.StandardModel.EllipticFamilies

/-! # The ordinary level comparison on the assembled critical parameter -/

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
open LevelComparison EllipticFamilies

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M p₁ p₂ p₃ v₁ k₁

/-- Compare the ordinary forms on one global lift of the critical parameter
using the proper terms and the individual stable contributions at a level. -/
def CriticalLevelStatement : Prop :=
  CriticalFibreStatement.{B,M,U₁,v₁,k₁,V₁} →
  HeckeFibreStatement.{v₁,k₁,M,B} → HeckeCorollaryStatement.{M,B} →
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement →
  HeckeSumStatement.{M,0} → HeckeComparisonStatement.{M,0} →
  HeckeSplitStatement.{v₁,k₁,0,M} → FixedRadiusStatement.{v₁,0,k₁} →
  HeckeJointStatement.{v₁,0,k₁,0} → HeckeOrdinaryStatement.{v₁} → HeckeDiscreteStatement.{0} →
  HeckePartitionStatement.{0} → HeckeMultiplicityStatement.{0} →
  FibreComparisonStatement.{U₁,V₁} → SigmaApplicationStatement.{U₁,V₁} →
  LevelComparisonStatement.{p₁,p₂,p₃,M,v₁,k₁,U₁,V₁,B,0} →
  LevelSumsStatement.{p₁,p₂,p₃,k₁,v₁,M} → WeylRegroupingStatement.{p₁,p₂} →
  EndoscopicRegroupingStatement.{p₁,p₂,p₃} →
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (_res : J.Resolutions) (e : J.simple),
    let φ := E.linear assembled deg
    let G := J.stage e
    let t := D.t φ
    let c := D.c φ
    let q := G.T.transfer.val
    ∀ {Idx' : Type M} (O : HeckeSystem G.X Idx')
      (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D) (S : ℝ → O.Forms),
      O.Stabilizes I R S → HeckeSpectrum.Expands G.X.V (I t) (R t) (G.invariant t) →
    ∀ {V : Type v₁} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Subsingleton V] {κ : Type k₁} (L : HeckeLevi G.X V κ)
      [Fintype κ] [∀ l, Fintype (RegularClass (L.family.levi l))], L.Ordinary →
      G.D.CommonNorms → (∀ U h, (G.D.level U h).Characters G.D.reductive) →
      (∀ U h, (G.D.level U h).Full G.D.reductive) →
      ∃ C R' C'', O.Expansions I R S C R' C'' ∧ O.Specializes D q C C'' ∧
        C t = G.invariant t ∧
        ∀ (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ)
          (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0})
          (h : SigmaStatement) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group),
          let ψ := CriticalRow.genericImage (datumLGroup (J.datum e.val)) ξ
          let H₀ := outerStabilizer (J.datum e.val) ψ
          ∀ (A : Coefficient.GlobalData E.setting.K (J.datum e.val))
            (X : ComponentForms ψ (H.Y e.val).D (J.σ e.val) E.places.u₀) (T : Fibres X),
            X.Identities hs ha → H.iota e.val = (arthurCoefficient A : ℂ) →
            (∀ f : J.system.Test e.val,
              ∃ (U : Finset (FinitePlace E.setting.K)) (hU : G.X.V ⊆ U) (fU : G.X.Level U)
                (Y : O.Tests) (e₀ : Idx'),
                includeLevel fU = ⟨f.val, f.property.1⟩ ∧ O.Matching U fU Y ∧
                let d := G.D.level U hU
                let A₀ := d.fibre (q ∘ classOf) t c
                let value := fun j => O.contribution D q C'' φ j (Y j)
                let S₀ := (X.terms hs ha).S
                let sign := fun x : S₀ => (((X.terms hs ha).sign x : ℤ) : ℂ)
                L.AtRadius d t (I t) ∧ e₀ ∈ O.active U ∧ O.iota e₀ = 1 ∧
                value e₀ = stable J φ e.val f ∧
                Nonempty (RegularAt.{p₁,p₂,v₁,k₁} L d A₀ fU (I := S₀) T.weyl H₀.index 1
                  sign (fun x j => T.op x j f)) ∧
                Nonempty (EllipticAt.{p₁,p₂,p₃,M} (O.active U) O.iota
                  (LevelSums.replace value e₀ (M₀ e f)) (I := S₀) X.barred.group T.reps
                  h.constants H₀.index 1 (X.barred.proj ψ.distinguished).val ψ.s sign
                  (fun x y => T.endo x y f))) →
            Grouped X hs ha h (distributions J φ M₀ e)
              (classicalConstant H₀ ψ.Components) T ∧
            (Descends X hs T → ClassicalComparison J φ M₀ hs ha h e A X)

end Langlands.Endoscopy.Tempered
