import Langlands.Endoscopy.Tempered.CriticalRealizationStatement
import Langlands.Stabilization.StandardModel.LevelComparison

/-! # The ambient twisted comparison for a repeated critical parameter -/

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
open LevelComparison

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M p₁ p₂ p₃ v₁ k₁

/-- The parameter in the ambient group under the specified embedding. -/
def CriticalRow.ambientImage {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n} (A : EndoscopicDatum N a₀)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* A.group) : ParameterImage N.toMatrixLGroup R₀ :=
  genericImage N.toMatrixLGroup ((Subgroup.inclusion A.le).comp ξ)

/-- Use the repeated block to exclude the discrete linear term and the
endoscopic datum to produce a twisted lift of the same parameter. -/
def CriticalTwistStatement : Prop :=
  TwistedBalanceStatement.{B,M,U₁,V₁} → TwistedSigmaStatement.{U₁,V₁} →
  FibreComparisonStatement.{U₁,V₁} →
  HeckeSplitStatement.{v₁,k₁,0,M} → FixedRadiusStatement.{v₁,0,k₁} →
  HeckeJointStatement.{v₁,0,k₁,0} → HeckeOrdinaryStatement.{v₁} → HeckeLevelsStatement →
  HeckeDiscreteStatement.{0} →
  LevelComparisonStatement.{p₁,p₂,p₃,M,v₁,k₁,U₁,V₁,B,0} →
  LevelSumsStatement.{p₁,p₂,p₃,k₁,v₁,M} → WeylRegroupingStatement.{p₁,p₂} →
  EndoscopicRegroupingStatement.{p₁,p₂,p₃} →
  ∀ (h : SigmaStatement) {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group),
    let ψ := CriticalRow.ambientImage (J.datum e.val) ξ
    let φ := E.linear assembled deg
    let t := D.t φ
    let c := D.c φ
    (∀ u, a₀ (ξ u).val.2 = 1) → N.twist ^ 2 ∈ N.dual →
    Reductive ψ.centralizer → neutral ψ.centralizer = ψ.centralizer →
    (ψ.twisted N.twist).Nonempty ∧ Nonempty (TwistedBarred N ψ) ∧
    ∀ (T : TwistedBarred N ψ),
      (Nonempty (WeylFibre T.group T.fibre) ∧ ∃ R, EllReps T.group T.fibre R) ∧
      ∀ (Y : TwistedValues Z T) (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ)
        (C : ℝ → Z.U.ClassParts Z.D) (I : Z.D.space →ₗ[ℂ] ℂ) (R : Z.U.LevelParts Z.D)
        (A : AutomorphicModel Z.D), D.Classifies A → H.Specializes D id C C' →
        ExpandsAt Z.V I R → HeckeSpectrum.Expands Z.V I R (C t) →
      ∀ {V : Type v₁} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V] {κ : Type k₁} (L : HeckeLevi Z V κ)
        [Fintype κ] [∀ l, Fintype (RegularClass (L.family.levi l))],
        let sign := fun _ : Unit => ((Y.sign : ℤ) : ℂ)
        (∀ f : Z.D.space,
          ∃ (U : Finset (FinitePlace E.setting.K)) (fU : Z.Level U) (d : HeckeJoint Z U),
            includeLevel fU = f ∧ L.AtRadius d t I ∧
            (∀ a : d.pairs, L.main d fU a ≠ 0 → ∃ χ, D.c χ = classOf (d.family a) ∧ χ.val.val.Nodup) ∧
            Nonempty (RegularAt.{p₁,p₂,v₁,k₁} L d (d.fibre (id ∘ classOf) t c) fU (I := Unit)
              (S := fun _ => T.fibre) (fun _ => Y.weyl) 1 2 sign (fun _ => Y.op f))) →
        (∀ (f : Z.D.space) (F : J.system.Fam), J.system.Matches f F.val →
          Nonempty (EllipticAt.{p₁,p₂,p₃,M} (H.support J.datum J.ell J.σ F) H.iota
            (fun j => predicted J φ M₀ j (J.system.member j F)) T.group (fun _ : Unit => Y.reps)
            h.constants 1 2 (T.proj (twistedInclusion N ψ ψ.distinguished)).val 1 sign
            (fun _ => Y.endo f))) →
        (∃ X : TwistedBalance.Expansion J φ M₀ C h T,
          X.scale = (1 / 2 : ℂ) * ((Y.sign : ℤ) : ℂ) ∧ X.value = Y.value) ∧
        Balanced J φ M₀

end Langlands.Endoscopy.Tempered
