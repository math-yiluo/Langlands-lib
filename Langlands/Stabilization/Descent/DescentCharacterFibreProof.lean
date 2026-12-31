import Langlands.Stabilization.Descent.DescentCharacterFibre

/-! # The character criterion for the image of presented data -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy Endoscopy.MW Endoscopy.Nonstandard Global GeometricCoefficients
open DescentFibre InertiaDiagram DescentParameters DescentDiagram DescentCharacterFibre
open scoped Classical RestrictedProduct

namespace DescentCharacterFibre

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
  {R : DescentChart X.L} [IsTopologicalGroup R.A]
  {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
  {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
  {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}

private theorem equations (parameters : DescentParametersStatement.{0}) (E : Edges M σ)
    (p : Quot (@related F _ _ X V R S _ π s₀) → R.Parameters)
    (hr : ∀ z, z ∈ Set.range p ↔ z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a) :
    E.Tests p := by
  intro G _ _ K U _ _ Q₁ Q₂ Q _ _ _ _ _ _ b q₁ q₂ q₃ dual d₁ d₂ hb hsur h₁ h₂ he₁ he₂ he₃
  -- A representative of the quotient need only be a cochain.
  have hsep (a c : E.H) (h : ∀ v, d₂ v a = d₂ v c) : a = c := by
    apply div_eq_one.mp
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (R.localKernel X.base.localization) (a / c).val
    change R.localClass X.base.localization t = (a / c).val at ht
    have hm : R.localClass X.base.localization t ∈ E.H := ht.symm ▸ (a / c).property
    have htc : (⟨_, hm⟩ : E.H) = a / c := Subtype.ext ht
    apply Subtype.ext
    rw [← ht]
    apply (QuotientGroup.eq_one_iff _).mpr
    intro v
    exact h₂ v t hm (by rw [htc, map_div]; exact div_eq_one.mpr (h v))
  obtain ⟨hann, hpair⟩ := parameters (Place F) (Outside V) G K U Q₁ Q₂ Q b q₁ q₂ q₃
    R.Parameters (fixed σ) E.H E.p₁ E.p₂ _ E.r (fun v => (E.φ v).range) dual d₁ d₂
    hb hsur h₁ hsep he₁ he₂ he₃
  refine ⟨hann, ?_⟩
  intro ω₁ ω₂ hw₁ hw₂
  obtain ⟨hf, ht⟩ := hpair E.s E.a ω₁ ω₂ hw₁ hw₂
  exact ⟨fun z => (hr z).trans (hf z), fun j z =>
    (hr z).trans (ht (p j) ((hr (p j)).mp ⟨j, rfl⟩) z)⟩

end DescentCharacterFibre

theorem descentCharacterFibre : DescentCharacterFibreStatement := by
  intro fibreTh edges restriction forward realize sectionTh inertiaTh chart central localTh parameters
    F _ _ X V R _ A C _ _ _ P S _ π s₀ M σ D ρ Z hact hs
  obtain ⟨p₁, p₂, r, φ, he, hφ, e, heq⟩ :=
    fibreTh edges restriction forward realize sectionTh inertiaTh chart X V R P π s₀ M
  -- Both first maps have the same value on every lifted cycle.
  obtain ⟨_, _, hk⟩ :=
    (edges R X.base.localization π M.kills M.contains M.differential).2
  have hfix (z : R.Parameters) : p₁ z ∈ fixed σ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R.liftedBoundaries z
    intro w
    change σ w (p₁ (R.parameter x)) = p₁ (R.parameter x)
    rw [(he x).1, ← hact, (hk x).2.1 w, (hk x).1]
  obtain ⟨H, hH, hin, hfactor⟩ := localTh central edges R X.base.localization D ρ Z
    M.contains M.differential
  obtain ⟨p₂', hp₂, _⟩ := hfactor p₂ (fun x => (he x).2.1)
  have hv (z : R.Parameters) : (p₂' z).val = p₂ z := DFunLike.congr_fun hp₂ z
  have ha : R.localClass X.base.localization M.a ∈ H :=
    hin M.a (by rw [M.represents]; exact X.cocycle)
  let E : Edges M σ :=
    { H := H
      p₁ := p₁.codRestrict (fixed σ) hfix
      p₂ := p₂'
      s := ⟨s₀, hs⟩
      a := ⟨_, ha⟩
      first := rfl
      second := rfl
      r := r
      φ := φ
      formulas := fun x => ⟨(he x).1, (hv _).trans (he x).2.1, (he x).2.2⟩
      covering := hφ }
  let p := fun j => (e j).val
  have hr (z : R.Parameters) : z ∈ Set.range p ↔
      z ∈ fibre E.p₁ E.p₂ E.r (fun v => (E.φ v).range) E.s E.a := by
    have hc : z ∈ Set.range p ↔ z ∈ condition M p₁ p₂ r φ := by
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).property
      · intro hz
        exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
    rw [hc]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨Subtype.ext h₁, Subtype.ext ((hv z).trans h₂), h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨congrArg Subtype.val h₁, (hv z).symm.trans (congrArg Subtype.val h₂), h₃⟩
  exact ⟨E, p, hH, fun _ _ h => e.injective (Subtype.ext h), heq, hr,
    equations parameters E p hr⟩

end Langlands.Stabilization.Descent
