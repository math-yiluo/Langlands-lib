import Langlands.Stabilization.Geometric.DiscreteNormFibres
import Langlands.Stabilization.Geometric.EqualLevelRange
import Langlands.Stabilization.Geometric.ParabolicLeviExpansion

/-! # Admissible trace data at the common level -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r s z

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {C : CoefficientSystem.{u,v,w,r} F}
    {Y : C.Resolved} {A : CoefficientCase.{u,v,w,r} F}

theorem CoefficientSystem.Resolved.formSupport (Y : C.Resolved) (ha : A ∈ Y.cases)
    (k : GeometricRange) : A.C.FormSupport k := by
  obtain ⟨i,rfl⟩ := ha
  exact ((Y.supported i).2 k).1

namespace GeometricLeviExpansion.ParabolicData

variable {L : OrbitalLevis A} {X : GeometricLeviExpansion.{u,v,w,r,s} L}
    (P : X.ParabolicData) (T : GeometricTrace A)

/-- Hypotheses for the geometric expansions, before the current local
comparison. The coefficient induction is only on proper Levi subgroups. -/
structure ExpansionInputs (Y : C.Resolved) : Prop where
  member : ∀ j, (L.levi j).M ∈ Y.cases
  restriction : ∀ j i, ((X.inner j).levi i).RestrictionLaws
  generated : ∀ j, (X.inner j).InvariantGenerated ∧ (X.inner j).ProperGenerated
  induction : ∀ j, (X.inner j).OrbitalComparison
  weight : ∀ j e, ((L.levi j).M.C.proper.aux e).weight ≠ 0
  support : ∀ f ∈ A.T.adm, ∀ j, (X.inner j).WeightedSupport (fun γ => X.I j γ f)
  invariant : ∀ f ∈ A.T.adm, T.invariant f - A.C.invariantForm orbital f =
    ∑ᶠ j, X.ratio j * ∑ᶠ γ ∈ (X.inner j).Γ, (L.levi j).M.C.a γ * P.ordinary j γ f
  quasi : A.G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ A.T.adm, ∀ j,
    ∀ γ ∈ (X.inner j).Γ, X.I j γ f = P.ordinary j γ f
  comparison : ∀ f ∈ A.T.adm, ∃ g : ∀ e, (A.C.proper.aux e).tests.space,
    (∀ e, (A.C.proper.aux e).Match f (g e)) ∧
    Nonempty (LeviComparison.{u,r,s} A.G (fun e => (A.C.proper.aux e).weight)
      (fun e => T.lowerValue e (g e) - A.C.lowerForm orbital e (g e))
      X.ratio (X.rows f) (X.stableValue f))

/-- Ordinary support and the two local conclusions used in §9. -/
structure LocalInputs : Prop where
  orbital : ∀ j γ, (L.levi j).M.C.a γ ≠ 0 → γ ∈ (L.levi j).M.D.Γorb
  weighted : ∀ f ∈ A.T.adm, ∀ j, ∀ γ ∈ (L.levi j).M.D.Γorb,
    X.I j γ f = P.ordinary j γ f
  stable : A.G.toMultipleGroup.IsQuasiSplit → X.StableLocal

namespace ExpansionInputs

variable {P T} (E : P.ExpansionInputs T Y)

include E in
theorem ordinary (j : L.Index) (γ : (L.levi j).M.D.Γ) (hn : (L.levi j).M.C.a γ ≠ 0) :
    γ ∈ (X.inner j).Γ :=
  ((orbitalSupport (X.inner j)).2.2.2.2 (E.generated j).1 (E.generated j).2).2.1 γ hn

include E in
theorem covers (j : L.Index) : (L.levi j).M.C.Covers orbital (X.inner j).ΓE (X.inner j).ΔE :=
  ((orbitalSupport (X.inner j)).2.2.2.2 (E.generated j).1 (E.generated j).2).2.2.1

include E in
theorem equations (ha : A ∈ Y.cases) (hm : A.C.proper.Matches)
    (f : A.T.space) (hf : f ∈ A.T.adm) :
    T.invariant f = P.parabolic.invariantPar f + ∑ᶠ γ, A.C.invariantTerm orbital f γ ∧
    T.endoscopic f = P.parabolic.endoscopicPar f + ∑ᶠ γ, A.C.endoscopicTerm orbital f γ ∧
    ∀ h, T.residual h f = P.parabolic.stablePar f + ∑ᶠ δ, A.C.residualTerm orbital f δ := by
  apply P.expansions T f E.restriction E.ordinary (E.invariant f hf)
  refine ⟨Y.formSupport ha orbital, hm, ?_, ?_, E.comparison f hf⟩
  · intro h
    exact ⟨E.ordinary, (fun j γ => P.ordinary j γ f), E.quasi h f hf, E.invariant f hf⟩
  · exact fun j => ⟨Y.formSupport (E.member j) orbital, E.support f hf j,
      E.covers j, (E.induction j).2, E.weight j⟩

variable [DecidableEq (Place F)] {Q : GlobalCentre A.G}
    {hT : Q.TranslationInvariant A.Z A.V A.T.space} {J : A.D.CentralJordan Q hT}

/-- Assemble the geometric and spectral expansions for the very same trace. -/
def traceData (ha : A ∈ Y.cases) (q : FinitePlace F) (hq : Sum.inr q ∈ A.V)
    (hi : ∀ B ∈ Y.cases, Sum.inr q ∈ B.V → B.RangeInputs)
    (hd : A.C.EqualLevelDescent J) (hl : P.LocalInputs)
    (B : GeometricTrace.DiscreteData.{u,v,w,r,z} T) :
    A.C.AdmissibleTraceData J := by
  have eqs := E.equations ha (hi A ha hq).transfer
  have hf := ((geometricExpansion A.C).1 orbital (Y.formSupport ha orbital)).2.2.2.1
  have ho (j : L.Index) (f : A.T.space) (h : f ∈ A.T.adm) :=
    (P.row j).ordinary_laws (L.levi j).places f (E.covers j) (E.induction j)
      (hl.orbital j) (hl.weighted f h j)
  have hs (h : A.G.toMultipleGroup.IsQuasiSplit) (j : L.Index) :=
    (P.row j).stable_laws (L.levi j).places A.D.stablyNull
      ((hl.stable h).1 j) ((hl.stable h).2 j)
  have hz : (0 : A.T.space) ∈ A.T.adm := A.T.adm.zero_mem
  exact {
    descent := hd
    P := Y.admissibleRange q hq hi
    covers := Y.admissibleRange_covers q hi ha hq
    Par := P.parabolic
    Pr := P.principal
    IT := T.invariant
    ITE := T.endoscopic
    SG := (T.invariant - T.proper : A.T.space →ₗ[ℂ] ℂ)
    Idisc := B.I.atNorm B.imNorm
    IdiscE := B.E.atNorm B.imNorm
    Sdisc := B.S.atNorm B.imNorm
    N := B.N
    imNorm := B.imNorm
    Inu := B.I.atCharacter
    InuE := B.E.atCharacter
    Snu := B.S.atCharacter
    invariant := fun f h => (eqs f h).1
    endoscopic := fun f h => (eqs f h).2.1
    stable := fun h f hg => (eqs f hg.1).2.2 h
    finiteI := fun f _ => (hf f).1
    finiteE := fun f _ => (hf f).2.1
    finiteS := fun _ f _ => (hf f).2.2
    spectral := B.reduction
    absolute := B.absolute
    spectralS := B.reductionS
    absoluteS := B.absoluteS
    proper := fun i => (ho (indices L i) 0 hz).1
    support := fun i => (ho (indices L i) 0 hz).2.1
    weighted := fun f h i => (ho (indices L i) f h).2.2
    nonprincipal := fun h i => (hs h (indices L i)).1
    principal := fun h i => (hs h (indices L i)).2
    regroup := fun f h => B.I.regroup B.imNorm f (B.finite f h).1
    regroupE := fun f h => B.E.regroup B.imNorm f (B.finite f h).2
    regroupS := fun h f hg => B.S.regroup B.imNorm f (B.finiteS h f hg)
    discComparison := B.comparison
    discStability := B.stability }

end ExpansionInputs
end GeometricLeviExpansion.ParabolicData
end Langlands.Stabilization.Geometric
