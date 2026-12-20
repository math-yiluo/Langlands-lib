import Langlands.Endoscopy.Tempered.LocalizedWeakStatement
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement

/-! # Connected families in the localized comparison -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Simultaneous

universe u v w i g r o a j y t x c G V f h b l d z p

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

/-- The two ambient indices used on connected tests. -/
abbrev sourceIndex : ℕ := (P.B.C.kind (P.B.P P.x).group).index

abbrev targetIndex : ℕ := (P.B.C.kind P.pair.split.pos.param.group).index *
  (P.B.C.kind P.pair.split.neg.param.group).index

/-- Aggregate a uniform number of copies and divide by the ambient index. -/
def scale (index copies : ℕ) : ℂ := (index : ℂ)⁻¹ * (copies : ℂ)

variable {H : Type b} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {Z : Type l} [Fintype Z] (σ : CharacterFamily.{b,l,d} H Z) (weight : Z → ℂ)

/-- Diagonal blocks of the stable trace on a connected test. Several raw
labels may contribute to one member of the selected family. -/
structure StableBlocks (copies : ℕ) (value : SchwartzBruhat H → ℂ) where
  I : Type z
  [finite : Fintype I]
  tag : I → Z
  coeff : I → ℂ
  grouped : ∀ a, (∑ j, if tag j = a then coeff j else 0) = (copies : ℂ) * weight a
  model : OccurrenceAction.{b,z,d,p}
    (fun j : I => (LinearMap.id : Module.End ℂ (σ.V (tag j))))
    (fun j => (P.targetIndex : ℂ)⁻¹ * coeff j)
    (fun j f => Character.finiteRankIntegratedAction ν (σ.rep (tag j)) (σ.adm (tag j)) f) value

attribute [instance] StableBlocks.finite

end TablePlace

open TablePlace

/-- Compute the two local terms separately and transfer their comparison
to the selected families on all matching connected tests. -/
def SelectedTraceStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    (D : Place.{x,c,G,V,f,h} N F) (k : X) (φ : SchwartzBruhat P.H → F),
    P.BlocksAt D k φ →
  ∀ (ε : (P.B.group P.x).X),
    (∀ s : P.H, (s : (P.B.group P.x).X) * ε = ε * (P.c s : (P.B.group P.x).X)) →
    MeasurePreserving P.c P.haar P.haar →
  ∀ {J : Type j} [Fintype J] [DecidableEq J] {W : J → Type y}
    [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
    (Y : ∀ d, Representation ℂ P.H (W d)) (hY : ∀ d, IsAdmissible (Y d))
    (T : ∀ d, (Y d).IntertwiningMap (Y d))
    (S : BlockResolution.{g,j,y,t,o,max g r} (restrictedInd P.R P.p)
      (occurrenceMap P.R P.p P.z) Y T) (n : ℕ), n ≠ 0 → (∀ d, S.count d = n) →
  ∀ {H : Type b} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {Z : Type l} [Fintype Z] (σ : CharacterFamily.{b,l,d} H Z) (weight : Z → ℂ)
    (ψ : SchwartzBruhat H → (D.target k).Y) (m : ℕ), m ≠ 0 →
    Nonempty (P.StableBlocks.{u,v,w,i,g,r,o,a,b,l,d,z,p} ν σ weight m
      (fun h => (D.target k).value (ψ h))) →
    let op := operatorSum P.haar Y hY T
    let st := σ.weighted ν weight
    let A := scale P.sourceIndex n
    let B := scale P.targetIndex m
    A ≠ 0 ∧ B ≠ 0 ∧
    (∀ f, (D.pair k).op (φ f) = A * op f) ∧
    (∀ h, (D.pair k).stable (ψ h) = B * st h) ∧
    ∀ matchTest : SchwartzBruhat P.H → SchwartzBruhat H → Prop,
      (∀ f h, matchTest f h → (D.target k).Matches (φ f) (ψ h)) →
      ∀ e : ℂ, (∀ f h, (D.target k).Matches f h → (D.pair k).stable h = e * (D.pair k).op f) →
        Proportional matchTest (A • op) (B • st) e ∧ Proportional matchTest op st (B⁻¹ * e * A)

end Langlands.Endoscopy.Tempered
