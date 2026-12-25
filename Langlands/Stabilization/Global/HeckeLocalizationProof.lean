import Langlands.Stabilization.Global.HeckeLocalization

/-! # From local presentations to regular and supplementary products -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe u i r k z d a₁ b₁ c₁ y₁ n s h m j v w t o p y x

private theorem matchedValue (cyc : OperatorTraceCyclicityStatement.{y₁,y})
    (lin : OperatorTraceLinearityStatement.{y})
    {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    {M : HaarData H} {M' : HaarData H'} {Q : Submodule ℂ (H → ℂ)}
    {Q' : Submodule ℂ (H' → ℂ)} {T : LiftedTrace.{y₁} M Q} {U : LiftedTrace.{y} M' Q'}
    {X : Type x} {f : X → Q} {g : X → Q'} (h : T.Matches U f g) :
    ∃ z : ℂ, ∀ α, U.value (g α) = z * T.value (f α) := by
  obtain ⟨a,b,I,hact,hlift⟩ := h
  refine ⟨a * b,fun α => ?_⟩
  let A := T.R T.lift ∘L T.induction.act (f α)
  let B := I.toContinuousLinearMap
  let C := I.symm.toContinuousLinearMap
  have aux := cyc _ _ A B C (T.traceClass _)
  have hcancel : A.comp (C.comp B) = A := by
    ext ξ
    change A (I.symm (I ξ)) = A ξ
    rw [I.symm_apply_apply]
  have hU : U.R U.lift ∘L U.induction.act (g α) = (a * b) • ((B.comp A).comp C) := by
    ext ξ
    obtain ⟨ζ,rfl⟩ := I.surjective ξ
    change U.R U.lift (U.induction.act (g α) (I ζ)) = (a * b) • I (A (I.symm (I ζ)))
    rw [hact, map_smul, hlift, I.symm_apply_apply, mul_smul]
    rfl
  unfold LiftedTrace.value
  rw [hU, (lin _).2.2 _ _ aux.1, aux.2.2, hcancel]

namespace PositiveCharacters

private theorem pullBlock {V : Type} {J : Type k} {X : Type x} {Y : Type m}
    {χ : J → X → ℂ} {ψ : J → Y → ℂ} {c : J → ℝ} (f : X → Y)
    (he : ∀ l α, ψ l (f α) = χ l α) (R : OrbitBlock V χ c) :
    ∃ S : OrbitBlock V ψ c, S.indices = R.indices := by
  let P (i : J) : Probe Y := ⟨(R.probe i).size,fun b => f ((R.probe i).test b),(R.probe i).coeff⟩
  refine ⟨{ indices := R.indices, S := R.S, Rank := R.Rank, order := R.order,
            weight := R.weight, probe := P, outside := ?_, terms := R.terms, source := R.source,
            n := R.n, mult := R.mult, entries := ?_, positive := R.positive,
            diagonal := R.diagonal, triangular := R.triangular }, rfl⟩
  · intro i hi l hl
    simpa only [Probe.eval, P, he] using R.outside i hi l hl
  · intro i hi l hl
    simpa only [Probe.eval, P, he] using R.entries i hi l hl

end PositiveCharacters

namespace FamilySystem
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a}
  (h : LocalizationLemmas.{u,i,r,k,z,d,a₁,b₁,c₁,y₁,n})
include h

private theorem regular {E : PositiveExpansion.{u,i,r,k,z} A}
    (K : PositiveExpansion.Localization.{u,i,r,d,a₁,b₁,c₁,y₁,k,z} E)
    (D : PositiveExpansion.Localization.Comparison.{u,i,r,k,z,d,a₁,b₁,c₁,y₁,n} K) :
    K.Regular := by
  have hr := fun v => (h.rows h.orbits h.standard h.separation h.interpolation
    (K.R v)).2 (D.presentation v)
  have hc := fun v => (h.cuspidal h.linear (K.R v) (D.separates v)).2
  exact ⟨⟨D.orbital.factors, D.orbital.transfer, D.orbital.stable,
    h.bounds K D.orbital.compact, D.spectral.tensor, D.spectral.ramified,
    fun v => (hc v).1, fun v => (hc v).2, fun v => (hr v).2.2.2.2 (D.formula v)⟩,
    fun v => (hr v).2.2.2.1 (D.classes v), fun v => (hr v).1⟩

end FamilySystem

open FamilySystem

theorem heckeLocalization : HeckeLocalizationStatement := by
  intro h F _ _ G _ W _ _ D L a A
  refine ⟨fun K d => FamilySystem.regular h K d, ?_⟩
  intro C B E
  constructor
  · intro blocks aux hb hl l
    have he (i : E.I) (X : A.Fam) : E.character i (E.families.symm X) = E.positive.character i X := by
      rw [Expansion.character, Equiv.apply_symm_apply]
      rfl
    have hp : E.positive.Bounded := by
      intro b
      obtain ⟨I,hI⟩ := hb b
      refine ⟨I,fun X hX i hi => ?_⟩
      have hv := hI (E.families.symm X) (by rwa [Equiv.apply_symm_apply]) i hi
      unfold FamilySystem.Expansion.term at hv
      erw [he i X] at hv
      exact hv
    obtain ⟨R,hr⟩ := ((blocks aux E.positive hp).2 hl).1 l
    obtain ⟨S,hs⟩ := PositiveCharacters.pullBlock E.families.symm he R
    exact ⟨S,hs.symm ▸ hr⟩
  · intro cyc lin P e q Y K d hq hm
    have reg := FamilySystem.regular h K d
    have hr := fun v => (h.rows h.orbits h.standard h.separation h.interpolation
      (K.R v)).2 (d.presentation v)
    refine ⟨⟨K,reg.inputs,reg.finite,hq,d.model,fun v => (d.presentation v).orbit,
      fun v => (hr v).2.1,fun v => (hr v).2.2.1,?_⟩,rfl⟩
    intro he τ hτ
    obtain ⟨j,_,hn,hi⟩ := hm he τ hτ
    exact ⟨j,fun htriv => hτ ((Y.trivial τ).mpr (hn htriv)),matchedValue cyc lin hi⟩

end Langlands.Stabilization.Global
