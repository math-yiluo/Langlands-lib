import Langlands.Stabilization.Geometric.EqualLevelDescent
import Langlands.Stabilization.Geometric.UnipotentVanishing

/-! # The trace formula inputs at a single set of places

Specialize Arthur, *A stable trace formula III*, §9, (9.3) and (9.4) to `V = S`.
The selected coefficient range permits evaluation of the orbital expansions
using elliptic coordinates on each admissible test.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientFamilies

open GeometricRange GlobalCentralTorus.UnramifiedProduct

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)] {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) {Q : GlobalCentre G}
    {hT : Q.TranslationInvariant Z S T.space} (J : D.CentralJordan Q hT)

/-- Inputs of Proposition 2.2 and §9 on admissible tests at `V = S`.
`N` indexes infinitesimal characters and `imNorm` is the norm of the imaginary part.
`Pr` marks the principal endoscopic datum of a Levi. -/
structure AdmissibleTraceData where
  descent : C.EqualLevelDescent J
  P : AdmissibleCoefficientRange.{u,v,w,r} F S
  covers : P.Covers C
  Par : ParabolicTerms.{u,v,w,r} T
  Pr : ∀ M : Par.Levi, (Par.term M).Endo → Prop
  IT : T.space → ℂ
  ITE : T.space → ℂ
  SG : T.space → ℂ
  Idisc : ℝ → T.space → ℂ
  IdiscE : ℝ → T.space → ℂ
  Sdisc : ℝ → T.space → ℂ
  N : Type u
  imNorm : N → ℝ
  Inu : N → T.space → ℂ
  InuE : N → T.space → ℂ
  Snu : N → T.space → ℂ
  invariant : ∀ f ∈ T.adm, IT f = Par.invariantPar f + ∑ᶠ γ, C.invariantTerm orbital f γ
  endoscopic : ∀ f ∈ T.adm, ITE f = Par.endoscopicPar f + ∑ᶠ γ, C.endoscopicTerm orbital f γ
  stable : G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ T.adm ⊓ D.stablyNull,
    SG f = Par.stablePar f + ∑ᶠ δ, C.residualTerm orbital f δ
  finiteI : ∀ f ∈ T.adm, (Function.support (C.invariantTerm orbital f)).Finite
  finiteE : ∀ f ∈ T.adm, (Function.support (C.endoscopicTerm orbital f)).Finite
  finiteS : G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ T.adm ⊓ D.stablyNull,
    (Function.support (C.residualTerm orbital f)).Finite
  spectral : ∀ f ∈ T.adm, HasSum (fun t => IdiscE t f - Idisc t f) (ITE f - IT f)
  absolute : ∀ f ∈ T.adm, Summable (fun t => ‖IdiscE t f - Idisc t f‖)
  spectralS : G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ T.adm ⊓ D.stablyNull,
    HasSum (fun t => Sdisc t f) (SG f)
  absoluteS : G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ T.adm ⊓ D.stablyNull,
    Summable (fun t => ‖Sdisc t f‖)
  proper : ∀ (M : Par.Levi) (γ : (Par.term M).basis.Γ),
    (Par.term M).coefficients.aEnd γ = (Par.term M).coefficients.a γ
  support : ∀ (M : Par.Levi) (γ : (Par.term M).basis.Γ), γ ∉ (Par.term M).basis.Γorb →
    (Par.term M).coefficients.a γ = 0
  weighted : ∀ f ∈ T.adm, ∀ M : Par.Levi, ∀ γ ∈ (Par.term M).basis.Γorb,
    (Par.term M).endoscopicWeighted γ f = (Par.term M).weighted γ f
  nonprincipal : G.toMultipleGroup.IsQuasiSplit →
    ∀ (M : Par.Levi) (e : (Par.term M).Endo), ¬ Pr M e →
      ∀ δ, ((Par.term M).endo e).stableWeighted δ = 0
  principal : G.toMultipleGroup.IsQuasiSplit →
    ∀ (M : Par.Levi) (e : (Par.term M).Endo), Pr M e →
      ∀ δ, ∀ g ∈ D.stablyNull, ((Par.term M).endo e).stableWeighted δ g = 0
  regroup : ∀ f ∈ T.adm, ∀ t, Idisc t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, Inu ν f
  regroupE : ∀ f ∈ T.adm, ∀ t, IdiscE t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, InuE ν f
  regroupS : G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ T.adm ⊓ D.stablyNull,
    ∀ t, Sdisc t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, Snu ν f
  discComparison : ∀ f ∈ T.adm, ∀ ν, InuE ν f = Inu ν f
  discStability : G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ T.adm ⊓ D.stablyNull, ∀ ν, Snu ν f = 0

namespace AdmissibleTraceData

variable {C J} (A : C.AdmissibleTraceData J)
    (hrec : CoefficientRecursionStatement.{u,v,w,r}) (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})

include A hrec hrange hvan

/-- The translated sum (9.3) on the admissible subspace. -/
theorem endoscopic_sum (f : T.space) (hf : f ∈ T.adm) :
    ∑ᶠ z : Q.BoundedQuotient Z S,
      ((emptyIndexed D).translateEndoscopicUnipotentForm C Q hT C (emptyUnit D) z f -
        (emptyIndexed D).translateUnipotentForm C Q hT (emptyUnit D) z f) = 0 := by
  obtain ⟨hi, he, _⟩ := A.P.terms_eq C hrange A.covers f hf
  have hI := A.invariant f hf
  have hE := A.endoscopic f hf
  have fi := A.finiteI f hf
  have fe := A.finiteE f hf
  rw [hi] at hI fi
  rw [he] at hE fe
  exact hvan.2.2.1 (emptyIndexed D) C C.ellipticOnly Q hT J (emptyUnit D) A.Par A.IT A.ITE
    A.Idisc A.IdiscE A.imNorm A.Inu A.InuE f hI hE fi fe
    (C.ellipticOnly_difference hrec A.descent.elliptic)
    (fun z α hα => ⟨A.descent.invariant.unip z α hα,
      fun ha => (A.descent.translate z α ⟨ha,hα⟩).1⟩)
    A.descent.invariant_noncentral
    (fun z α hα => A.descent.invariant.central z α hα (A.descent.translate z α hα).2)
    (C.finite_endoscopic_elliptic f fe) (C.finite_elliptic f fi)
    (fun z => C.finite_endoscopic_unipotent (Q.classTranslate T hT z f))
    (fun z => C.finite_unipotent (Q.classTranslate T hT z f))
    (A.spectral f hf) (A.absolute f hf) A.proper A.support (A.weighted f hf)
    (A.regroup f hf) (A.regroupE f hf) (A.discComparison f hf)

/-- The translated sum (9.4) on stably null admissible tests. -/
theorem stable_sum (h : G.toMultipleGroup.IsQuasiSplit) (f : T.space)
    (hf : f ∈ T.adm ⊓ D.stablyNull) :
    ∑ᶠ z : Q.BoundedQuotient Z S,
      (emptyIndexed D).translateStableUnipotentForm C Q hT C h (emptyUnit D) z f = 0 := by
  have hb := (A.P.terms_eq C hrange A.covers f hf.1).2.2
  have hS := A.stable h f hf
  have fs := A.finiteS h f hf
  rw [hb] at hS fs
  exact hvan.2.2.2 (emptyIndexed D) C C.ellipticOnly Q hT J h (emptyUnit D) A.Par A.Pr A.SG
    A.Sdisc A.imNorm A.Snu f hf.2 hS
    (fun δ _ => C.ellipticOnly_residual hrec A.descent.elliptic h δ)
    (fun z β hβ => ⟨(A.descent.stable h).unip z β hβ,
      fun hb' => (A.descent.translateE h z β ⟨hb',hβ⟩).1⟩)
    (A.descent.stable_noncentral h)
    (fun z β hβ => (A.descent.stable h).central z β hβ (A.descent.translateE h z β hβ).2)
    (C.finite_stable_elliptic h f fs) (A.spectralS h f hf) (A.absoluteS h f hf)
    (A.nonprincipal h) (A.principal h) (A.regroupS h f hf) (A.discStability h f hf)

end AdmissibleTraceData
end Langlands.Stabilization.Geometric.CoefficientFamilies
