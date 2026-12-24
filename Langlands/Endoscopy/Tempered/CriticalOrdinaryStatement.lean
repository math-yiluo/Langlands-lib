import Langlands.Endoscopy.Tempered.CriticalLevelStatement
import Langlands.Endoscopy.Tempered.CriticalDescentStatement
import Langlands.Endoscopy.Tempered.CriticalPrincipalStatement
import Langlands.Stabilization.Global.HeckeTwisted
import Langlands.Stabilization.Global.HeckeParameterSplit

/-! # Ordinary comparison at the quasisplit site of a critical simple datum -/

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
open LevelComparison

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁
open Filter
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global
open Spectral.AdelicTwist.Stability
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

/-- From a stable expansion at a twisted datum and the finite-level ordinary
inputs, obtain the classical comparison on the same realization and component forms. -/
def CriticalOrdinaryStatement : Prop :=
  CriticalPrincipalStatement.{r₁,u₁} → HeckeConnectedStatement.{r₁,u₁} →
  HeckeProperStatement.{r₁,u₁} →
  CriticalDescentStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,V₁,0} →
  CriticalLevelStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    0,V₁,0,p₁,p₂,p₃,0,0} → CriticalFibreStatement.{B,0,0,0,0,V₁} →
  FibreDescentStatement.{0,V₁} → TorusComparisonStatement → RankOneStatement.{0,V₁} →
  RankOneCoverStatement → FixedTorusStatement → ParameterImageStatement.{0,V₁,0} →
  HeckeFibreStatement.{0,0,0,B} → HeckeCorollaryStatement.{0,B} →
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement →
  HeckeSumStatement.{0,0} → HeckeComparisonStatement.{0,0} →
  HeckeSplitStatement.{0,0,0,0} → FixedRadiusStatement.{0,0,0} →
  HeckeJointStatement.{0,0,0,0} → HeckeOrdinaryStatement.{0} → HeckeDiscreteStatement.{0} →
  HeckePartitionStatement.{0} → HeckeMultiplicityStatement.{0} →
  FibreComparisonStatement.{0,V₁} → SigmaApplicationStatement.{0,V₁} →
  LevelComparisonStatement.{p₁,p₂,p₃,0,0,0,0,V₁,B,0} →
  LevelSumsStatement.{p₁,p₂,p₃,0,0,0} → WeylRegroupingStatement.{p₁,p₂} →
  EndoscopicRegroupingStatement.{p₁,p₂,p₃} →
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N)
    {K : AdelicLevels E.setting.K Z.G} {ram : Finset (FinitePlace E.setting.K)} {Idx : Type w₁}
    {θ : AdelicTwist E.setting.K Z.G} {S : AdelicSpectrum.{v₁,w₁} θ K ram Idx}
    {Idx₀ : Type u₁} {Δ : Diagram.{r₁,u₁} E.setting.K Idx₀} {Ω : HeckeDiagram Δ}
    {B₁ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} (P₀ : Ω.Twisted B₁) (_inputs : Ω.Inputs)
    {C' : ℝ → P₀.system.Classes} (J : P₀.system.SimpleFamily D C' B₁.L B₁.a)
    (_res : J.Resolutions) (e : J.simple) (P₁ : Ω.Principal (P₀.site e.val)),
    let H := P₀.system
    let φ := E.linear assembled deg
    let G := J.stage e
    let t := D.t φ
    let c := D.c φ
    let q := G.T.transfer.val
    let i := P₀.site e.val
    let qs := P₀.quasi e.val
    let O := P₁.system
    let I := (Ω.C i).invariant
    let R := Ω.R i
    let S := P₁.forms
    let e₀ : AllClasses (Δ.site i).S := .inl
      ⟨Setting.ClassesWith.mk (Δ.site i).S.principal (P₁.relevant qs), qs, P₁.relevant qs, rfl⟩
    (∃ R₀, G.X.StableExpansion (P₀.forms t e.val) R₀ (C' t e.val)) →
    (∀ᶠ U : Finset (FinitePlace E.setting.K) in atTop, ∀ f : G.X.Level U,
      Finsupp.mapDomain classOf (R t U f) = G.invariant t (includeLevel f)) →
    ∀ {V : Type 0} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Subsingleton V] {κ : Type 0} (L : HeckeLevi G.X V κ)
      [Fintype κ] [∀ l, Fintype (RegularClass (L.family.levi l))], L.Ordinary →
      G.D.CommonNorms → (∀ U h, (G.D.level U h).Characters G.D.reductive) →
      (∀ U h, (G.D.level U h).Full G.D.reductive) →
      ∃ C R' C'', O.Expansions I R S C R' C'' ∧ O.Specializes D q C C'' ∧
        C t = G.invariant t ∧
        ∀ (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ)
          (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0})
          (h : SigmaStatement) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group)
          (A : E.Realization J e ξ) (T : A.Selection) (j : E.D.A),
          let D₀ := T.data h.2.1 j
          let ψ := D₀.ψ
          let H₀ := outerStabilizer (J.datum e.val) ψ
          ∀ (B₀ : Coefficient.GlobalData E.setting.K (J.datum e.val))
            (X : ComponentForms ψ D₀.hecke D₀.symm E.places.u₀),
            X.Identities hs ha → (E.regime ≠ .regular → Nonempty (RankOneCover ψ.centralizer)) →
            H.iota e.val = (arthurCoefficient B₀ : ℂ) →
            ∃ W : ∀ x : ψ.Components,
                WeylFibre X.barred.group (X.barred.component (ψ.barredEquiv X.barred x)),
              (∀ x, FibreDescent.AtMostOneRegular (W x)) ∧
              ∀ (op : ∀ x, (W x).W → J.system.Test e.val → ℂ)
                (endo : ψ.Components → ComplexGL X.barred.m → J.system.Test e.val → ℂ),
                let F : Fibres X := ⟨W, fun x => X.barred.ellReps h.1 (ψ.barredEquiv X.barred x),
                  fun x => X.barred.ellReps_spec h.1 (ψ.barredEquiv X.barred x), op, endo⟩
                (∀ x, (∃ w, ((W x).action w - 1).det ≠ 0) →
                  ∃ w, ((W x).action w - 1).det ≠ 0 ∧ ∃ L : J.system.Test e.val →ₗ[ℂ] ℂ,
                    op x w = L ∧ ∀ f g, L ((H.Y e.val).D.prodAt (J.σ e.val) (.inr E.places.u₀)
                      X.split f g) = X.opHere x f * X.opAway x g) →
                (∀ x, (F.reps x).Nonempty → Nonempty (FibreDescent.Endoscopic (Z := H.Y e.val) X F x)) →
                (∀ f : J.system.Test e.val, ∃ᶠ U : Finset (FinitePlace E.setting.K) in atTop,
                  ∀ (hU : G.X.V ⊆ U) (fU : G.X.Level U), includeLevel fU = ⟨f.val, f.property.1⟩ →
                  let d := G.D.level U hU
                  let A₀ := d.fibre (q ∘ classOf) t c
                  let S₀ := (X.terms hs ha).S
                  let sign := fun x : S₀ => (((X.terms hs ha).sign x : ℤ) : ℂ)
                  L.AtRadius d t (I t) ∧
                  Nonempty (RegularAt.{p₁,p₂,0,0} L d A₀ fU (I := S₀) F.weyl H₀.index 1
                    sign (fun x j => F.op x j f)) ∧
                  ∀ Y : ∀ j, (O.Y j).Level U,
                    (∀ j, (O.M j).Matches (includeLevel fU) (includeLevel (Y j))) →
                    let value := fun j => O.contribution D q C'' φ j (includeLevel (Y j))
                    Nonempty (EllipticAt.{p₁,p₂,p₃,0} (O.active U) O.iota
                      (LevelSums.replace value e₀ (M₀ e f)) (I := S₀) X.barred.group F.reps
                      h.constants H₀.index 1 (X.barred.proj ψ.distinguished).val ψ.s sign
                      (fun x y => F.endo x y f))) →
                ClassicalComparison J φ M₀ hs ha h e B₀ X

end Langlands.Endoscopy.Tempered
