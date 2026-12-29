import Langlands.Stabilization.Geometric.Descent.OrbitalLines
import Langlands.Stabilization.Geometric.Descent.BlockProjection
import Langlands.Stabilization.Geometric.Descent.RescaleProjection

/-! # Common normalization for families of ordinary slices -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block JordanSlice.GermTransport

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}

/-- A slice before any normalization of the singular orbital distributions
or comparison of the spans. -/
structure LineSlice (A : DistributionBasis χ S T) where
  H : GlobalKGroup F
  j : G.Indices S
  k : H.Indices S
  x : Q.ComponentPoints S (q.indicesAt S j)
  d : LocalDescendant q x k
  Z : GlobalCentralTorus H
  ζ : Z.Character
  U : GeometricTests ζ S
  D : DistributionBasis ζ S U
  J : JordanSlice d χ ζ
  R : J.GermTransport A D .ordinary
  part : χ.Part S
  cls : χ.SS S
  orbit : cls.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val
  conjugation : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k)

namespace LineSlice

variable {W : Set (LineSlice A)} {s : A.Γ → ℂˣ}

/-- Only orbital labels of blocks met by the family can change scale. -/
def Covers (W : Set (LineSlice A)) (i : A.Γ) : Prop :=
  i ∈ Set.range A.orbital ∧ ∃ X ∈ W, i.1 = X.part ∧ A.semisimple i = X.cls

/-- On overlaps, identify the entire transported sets. The span and line
conditions are needed for only one slice in each block. -/
structure Compatible (W : Set (LineSlice A)) : Prop where
  overlap : ∀ X ∈ W, ∀ Y ∈ W, X.part = Y.part → X.cls = Y.cls →
    Set.range X.R.ordinary = Set.range Y.R.ordinary
  exists_lines : ∀ X ∈ W, ∃ Y ∈ W, X.part = Y.part ∧ X.cls = Y.cls ∧
    Y.R.OrbitalLines Y.part Y.cls

theorem Compatible.lines (h : Compatible W) {X : LineSlice A} (hx : X ∈ W) :
    X.R.OrbitalLines X.part X.cls := by
  obtain ⟨Y, hy, hp, hc, I⟩ := h.exists_lines X hx
  have he := h.overlap X hx Y hy hp hc
  constructor
  · rw [he, hp, hc, I.span]
  · intro a ha hcls
    rw [he]
    exact I.line a (ha.trans hp) (hcls.trans hc)

/-- A single basis and change of scale realizing all the ordinary transports. -/
def Realizes (W : Set (LineSlice A)) (s : A.Γ → ℂˣ) : Prop :=
  (∀ i, s i ≠ 1 → Covers W i) ∧ ∃ hs : A.FixesRegular s,
    ∃ L : ∀ p c, (A.rescale s).Block p c, ∀ X ∈ W,
      ((X.R.rescale hs).onBlocks L).BasisOn (X.J.ordinaryFamily (assemble L) X.part)

theorem Compatible.scales (h : Compatible W) :
    ∃ s : A.Γ → ℂˣ, (∀ i, s i ≠ 1 → Covers W i) ∧ A.FixesRegular s ∧
      ∀ X ∈ W, X.R.NeutralInput s X.part X.cls := by
  have hex (i : A.Γ) : ∃ z : ℂˣ, (¬ Covers W i → z = 1) ∧
      (∀ δ : χ.RegularStableClass S, ∀ a ∈ δ.orbits, A.orbital a = i → z = 1) ∧
      (i ∈ Set.range A.orbital → ∀ X ∈ W, i.1 = X.part → A.semisimple i = X.cls →
        (z : ℂ) • A.invariant i ∈ Set.range X.R.ordinary) := by
    by_cases hi : Covers W i
    · obtain ⟨⟨a, rfl⟩, X, hx, hp, hc⟩ := hi
      obtain ⟨z, hz, hmem⟩ := (h.lines hx).line a hp hc
      refine ⟨z, fun hn => (hn ⟨Set.mem_range_self _, X, hx, hp, hc⟩).elim,
        fun δ b hb he => hz δ (A.orbital.injective he ▸ hb), fun _ Y hy hp' hc' => ?_⟩
      rw [h.overlap Y hy X hx (hp'.symm.trans hp) (hc'.symm.trans hc)]
      exact hmem
    · exact ⟨1, fun _ => rfl, fun _ _ _ _ => rfl,
        fun ha X hx hp hc => (hi ⟨ha, X, hx, hp, hc⟩).elim⟩
  refine ⟨fun i => (hex i).choose, fun i hi => by
    by_contra hn
    exact hi ((hex i).choose_spec.1 hn),
    fun δ a ha => (hex _).choose_spec.2.1 δ a ha rfl,
    fun X hx => ⟨(h.lines hx).span, fun a hp hc => ?_⟩⟩
  exact (hex _).choose_spec.2.2 (Set.mem_range_self a) X hx hp hc

theorem Compatible.realizes (h : Compatible W) : ∃ s, Realizes W s := by
  obtain ⟨s, hcov, hs, hi⟩ := h.scales
  have one (p : χ.Part S) (c : χ.SS S) : ∃ b : (A.rescale s).Block p c,
      ∀ X ∈ W, X.part = p → X.cls = c → Set.range b.form = Set.range X.R.ordinary := by
    by_cases hm : ∃ X ∈ W, X.part = p ∧ X.cls = c
    · obtain ⟨X, hx, rfl, rfl⟩ := hm
      have I := (blockInput_iff X.conjugation X.orbit hs).mpr (hi X hx)
      refine ⟨I.block, fun Y hy hp hc => ?_⟩
      exact ((X.R.rescale hs).ordinary_range X.conjugation).trans
        ((X.R.rescale_transported hs).trans (h.overlap X hx Y hy hp.symm hc.symm))
    · exact ⟨(A.rescale s).originalBlock p c, fun X hx hp hc => (hm ⟨X, hx, hp, hc⟩).elim⟩
  choose L hL using one
  exact ⟨s, hcov, hs, L, fun X hx =>
    (X.R.neutral_range hs X.orbit L).mpr (hL _ _ X hx rfl rfl)⟩

theorem Realizes.inputs (H : Realizes W s) {X : LineSlice A} (hx : X ∈ W) :
    X.R.NeutralInput s X.part X.cls := by
  obtain ⟨_, hs, L, hL⟩ := H
  have he := (X.R.neutral_range hs X.orbit L).mp (hL X hx)
  constructor
  · rw [← he, (L X.part X.cls).span, DistributionBasis.rescale_blockSpace]
  · intro a hp hc
    rw [← he, ← A.rescale_invariant]
    exact (L X.part X.cls).orbital a hp hc

theorem Realizes.compatible (H : Realizes W s) : Compatible W := by
  obtain ⟨hs, L, hL⟩ := H.2
  have hr := fun (X : LineSlice A) hx => (X.R.neutral_range hs X.orbit L).mp (hL X hx)
  refine ⟨fun X hx Y hy hp hc => ?_, fun X hx => ⟨X, hx, rfl, rfl, (H.inputs hx).lines hs⟩⟩
  rw [← hr X hx, ← hr Y hy, hp, hc]

theorem Realizes.unique (H : Realizes W s) {t : A.Γ → ℂˣ} (I : Realizes W t) : s = t := by
  funext i
  by_cases hi : Covers W i
  · obtain ⟨⟨a, rfl⟩, X, hx, hp, hc⟩ := hi
    exact X.R.line_unique X.conjugation ((H.inputs hx).orbital a hp hc)
      ((I.inputs hx).orbital a hp hc)
  · exact (not_ne_iff.mp (mt (H.1 i) hi)).trans (not_ne_iff.mp (mt (I.1 i) hi)).symm

theorem compatible_iff : Compatible W ↔ ∃! s, Realizes W s := by
  constructor
  · intro h
    obtain ⟨s, H⟩ := h.realizes
    exact ⟨s, H, fun _ I => I.unique H⟩
  · rintro ⟨_, H, _⟩
    exact H.compatible

theorem coefficients (s : A.Γ → ℂˣ) (L : ∀ p c, (A.rescale s).Block p c)
    (C : CoefficientFamilies.{u,v,w,r} A) (hi : C.EllipticInputs) :
    let B := assemble L
    let C' := (C.rescale s).onBlocks L
    C'.EllipticInputs ∧ (NoncentralComparison q C' ↔ NoncentralComparison q C) ∧
    (CentralComparison q C' ↔ CentralComparison q C) ∧
    ∀ a, C'.aEll (B.orbital a) = ((s (A.orbital a))⁻¹ : ℂˣ).val * C.aEll (A.orbital a) ∧
      ∀ (f : RawInvariant χ S) (K : ∀ i, Levels (G.component i).G),
        f.Projection (q := q) C' (B.orbital a) K ↔ f.Projection (q := q) C (A.orbital a) K := by
  have hi' := (C.rescale_inputs s).mpr hi
  exact ⟨((C.rescale s).onBlocks_inputs L).mpr hi',
    (onBlocks_noncentral q _ L hi').trans (rescale_noncentral q C s),
    (onBlocks_central q _ L hi').trans (rescale_central q C s),
    fun a => ⟨((C.rescale s).onBlocks_aEll L hi' a).trans (C.rescale_aEll s _),
      fun _ _ => (RawInvariant.onBlocks_projection L hi').trans
        (RawInvariant.rescale_projection s)⟩⟩

end LineSlice
end Langlands.Stabilization.Geometric.Descent
