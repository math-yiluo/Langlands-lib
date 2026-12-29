import Langlands.Stabilization.Geometric.Descent.NeutralBlock

/-! # Choosing the normalization of a semisimple block from orbital lines -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport

open DistributionBasis.Block

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {x : Q.ComponentPoints S (q.indicesAt S j)} {Z : GlobalCentralTorus H}
    {ζ : Z.Character} {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    {p : χ.Part S} {c : χ.SS S} {w : A.Γ → ℂˣ}

/-- Each orbital line meets the transported family, with the original
normalization prescribed at regular classes. -/
structure OrbitalLines (R : J.GermTransport A D .ordinary) (p : χ.Part S) (c : χ.SS S) : Prop where
  span : Submodule.span ℂ (Set.range R.ordinary) = A.blockSpace p c
  line : ∀ a, (A.orbital a).1 = p → A.semisimple (A.orbital a) = c →
    ∃ z : ℂˣ, (∀ δ : χ.RegularStableClass S, a ∈ δ.orbits → z = 1) ∧
      (z : ℂ) • A.invariant (A.orbital a) ∈ Set.range R.ordinary

/-- Outside the specified orbital labels the change of scale is trivial. -/
def SupportedAt (A : DistributionBasis χ S T) (p : χ.Part S) (c : χ.SS S)
    (w : A.Γ → ℂˣ) : Prop :=
  ∀ i, w i ≠ 1 → i ∈ Set.range A.orbital ∧ i.1 = p ∧ A.semisimple i = c

include h in
theorem line_unique {f : T.space →ₗ[ℂ] ℂ} {z t : ℂˣ}
    (hz : (z : ℂ) • f ∈ Set.range R.ordinary)
    (ht : (t : ℂ) • f ∈ Set.range R.ordinary) : z = t := by
  rw [← R.transported_ordinary, ← R.ordinary_range h] at hz ht
  obtain ⟨a, ha⟩ := hz
  obtain ⟨b, hb⟩ := ht
  let B := orbitVector (d.invariantOrbit D) R.ordinary
  have he : (t : ℂ) • B a = (z : ℂ) • B b := by
    unfold B
    rw [ha, hb, smul_comm]
  have hi := R.independent_ordinary h
  have hab := hi.eq_of_smul_apply_eq_smul_apply _ _ _ _ t.ne_zero he
  subst b
  exact Units.ext (hi.smul_left_injective a he.symm)

variable {R}

theorem OrbitalLines.choose (I : R.OrbitalLines p c) :
    ∃ w : A.Γ → ℂˣ, SupportedAt A p c w ∧ A.FixesRegular w ∧ R.NeutralInput w p c := by
  let P (i : A.Γ) := i ∈ Set.range A.orbital ∧ i.1 = p ∧ A.semisimple i = c
  have hex (i : A.Γ) : ∃ z : ℂˣ, (¬ P i → z = 1) ∧
      (∀ δ : χ.RegularStableClass S, ∀ a ∈ δ.orbits, A.orbital a = i → z = 1) ∧
      (P i → (z : ℂ) • A.invariant i ∈ Set.range R.ordinary) := by
    by_cases hi : P i
    · obtain ⟨⟨a, rfl⟩, hp, hc⟩ := hi
      obtain ⟨z, hz, hmem⟩ := I.line a hp hc
      refine ⟨z, fun hn => (hn ⟨Set.mem_range_self _, hp, hc⟩).elim,
        fun δ b hb he => hz δ ?_, fun _ => hmem⟩
      exact A.orbital.injective he ▸ hb
    · exact ⟨1, fun _ => rfl, fun _ _ _ _ => rfl, fun he => (hi he).elim⟩
  refine ⟨fun i => (hex i).choose, fun i hi => by
    by_contra hn
    exact hi ((hex i).choose_spec.1 hn),
    fun δ a ha => (hex _).choose_spec.2.1 δ a ha rfl, I.span, ?_⟩
  exact fun a hp hc => (hex _).choose_spec.2.2 ⟨Set.mem_range_self _, hp, hc⟩

theorem NeutralInput.lines (I : R.NeutralInput w p c) (hw : A.FixesRegular w) :
    R.OrbitalLines p c :=
  ⟨I.span, fun a hp hc => ⟨w (A.orbital a), fun δ ha => hw δ a ha, I.orbital a hp hc⟩⟩

include h in
theorem NeutralInput.unique {v : A.Γ → ℂˣ}
    (I : R.NeutralInput w p c) (J' : R.NeutralInput v p c)
    (hw : SupportedAt A p c w) (hv : SupportedAt A p c v) : w = v := by
  funext i
  by_cases hi : i ∈ Set.range A.orbital ∧ i.1 = p ∧ A.semisimple i = c
  · obtain ⟨⟨a, rfl⟩, hp, hc⟩ := hi
    exact R.line_unique h (I.orbital a hp hc) (J'.orbital a hp hc)
  · exact (not_ne_iff.mp (mt (hw i) hi)).trans (not_ne_iff.mp (mt (hv i) hi)).symm

variable (R)

theorem descend_span {B : T.space →ₗ[ℂ] ℂ} (hb : B ∈ Submodule.span ℂ R.transported) :
    ∃ E ∈ Submodule.span ℂ (coordinates D .ordinary k),
      AgreesOn (fun f v => J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary v) B E := by
  induction hb using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨E, rfl⟩ := hB
    exact ⟨E.val, Submodule.subset_span E.property, fun _ _ => R.transport_eval E.property⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨E, he, ha⟩ := h₁
    obtain ⟨E', he', ha'⟩ := h₂
    exact ⟨E + E', Submodule.add_mem _ he he',
      fun f v hv => congrArg₂ (· + ·) (ha f v hv) (ha' f v hv)⟩
  | smul z _ _ h₁ =>
    obtain ⟨E, he, ha⟩ := h₁
    exact ⟨z • E, Submodule.smul_mem _ z he, fun f v hv => congrArg (z • ·) (ha f v hv)⟩

theorem rescale_transported (hw : A.FixesRegular w) :
    (R.rescale hw).transported = Set.range R.ordinary := by
  rw [transported_ordinary]
  exact congrArg Set.range (funext fun _ => R.rescale_transport hw _)

variable {R} (hc : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val)
    (hw : A.FixesRegular w)

include h hc in
theorem blockInput_iff : (R.rescale hw).BlockInput p c ↔ R.NeutralInput w p c := by
  constructor
  · intro I
    have he := (R.neutral_range hw hc _).mp I.installed
    constructor
    · rw [← he, (I.block.install p c).span, DistributionBasis.rescale_blockSpace]
    · intro a hp hcls
      rw [← he, ← A.rescale_invariant]
      exact (I.block.install p c).orbital a hp hcls
  · intro I
    have he : Submodule.span ℂ (R.rescale hw).transported = (A.rescale w).blockSpace p c := by
      rw [R.rescale_transported hw, DistributionBasis.rescale_blockSpace, I.span]
    refine ⟨hc, h, fun b => ?_, fun i hi => ?_, fun a hp hcls => ?_⟩
    · refine ⟨(R.rescale hw).ordinary b, ?_, fun _ _ => (R.rescale hw).transport_eval _⟩
      rw [← he, transported_ordinary]
      exact Submodule.subset_span (Set.mem_range_self _)
    · apply (R.rescale hw).descend_span
      rw [he]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · obtain ⟨b, hb⟩ := I.orbital a hp hcls
      refine ⟨b, fun f t ht => ?_⟩
      change J.ambientGerm (A.rescale w) .ordinary f = J.descendantGerm D .ordinary t at ht
      rw [rescale_ambient hw] at ht
      change (A.rescale w).invariant (A.orbital a) f = _
      rw [A.rescale_invariant, ← hb]
      exact R.transport_eval _ ht

include h hc in
theorem orbitalLines_iff : R.OrbitalLines p c ↔
    ∃! w : A.Γ → ℂˣ, SupportedAt A p c w ∧ ∃ hw : A.FixesRegular w,
      (R.rescale hw).BlockInput p c := by
  constructor
  · intro I
    obtain ⟨w, hs, hr, hi⟩ := I.choose
    refine ⟨w, ⟨hs, hr, (blockInput_iff h hc hr).mpr hi⟩, ?_⟩
    rintro v ⟨hs', hr', hi'⟩
    exact NeutralInput.unique h ((blockInput_iff h hc hr').mp hi') hi hs' hs
  · rintro ⟨w, ⟨_, hr, hi⟩, _⟩
    exact ((blockInput_iff h hc hr).mp hi).lines hr

end Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport
