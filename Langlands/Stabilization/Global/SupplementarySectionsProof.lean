import Langlands.Stabilization.Global.SupplementarySections

/-! # Keeping the supplementary traces in finite orbit selection -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

namespace LocalFamily.Expansion.Rows
variable {A : LocalFamily.{j,p}} {P : LocalFamily.Expansion.{j,p,w,t} A}
  (R : LocalFamily.Expansion.Rows.{j,p,y,w,t} P)

private theorem select (hi : R.Interpolates) (hs : R.Sections) (he : R.Expands)
    (o : R.Orbit) : ∃ b, R.Selects o b := by
  obtain ⟨b, S, ho, _, hsec⟩ := hs o
  refine ⟨b, ?_⟩
  intro U V
  let J := U.biUnion R.terms ∪ V
  let T (m : A.E) := (J.image R.orbit).preimage (Sigma.mk m) sigma_mk_injective.injOn
  choose f hf using fun m => hi m (T m) (fun x => if Sigma.mk m x.val = o then 1 else 0)
  obtain ⟨X, hb, hX⟩ := hsec J f
  have ht (a : R.J) (ha : a ∈ J) :
      R.trace a X = if R.orbit a = o then 1 else 0 := by
    rw [hX a ha]
    split
    next =>
      have hmem : (R.orbit a).2 ∈ T (R.orbit a).1 :=
        Finset.mem_preimage.mpr (Finset.mem_image_of_mem R.orbit ha)
      exact hf _ ⟨_, hmem⟩
    next h =>
      have hne : R.orbit a ≠ o := fun e => h (e.symm ▸ ho)
      rw [ite_eq_right hne]
  refine ⟨X, hb, ?_, fun a ha => ht a (Finset.mem_union_right _ ha)⟩
  intro l hl
  rw [he, entry]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ht a (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl, ha⟩))]
  simp only [mul_ite, mul_one, mul_zero]

end LocalFamily.Expansion.Rows

namespace FamilySystem.PositiveExpansion.Localization
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : PositiveExpansion.{u,i,r,k,z} A}
  (K : Localization.{u,i,r,j,p,w,t,y,k,z} E)

private theorem select (hb : E.Bounded) (hin : K.Inputs) (hp : K.ProductRows)
    (o : K.Orbit) : ∃ b, K.Selects o b := by
  choose b hsel using fun v => (K.R v).select (hin.interpolation v)
    (hin.sections v) (hin.expansion v) (o v)
  obtain ⟨c, hc⟩ := hin.bounds b
  obtain ⟨U, hU⟩ := hb c
  refine ⟨c, ?_⟩
  intro T V
  let H := U ∪ (hp.support o).toFinset
  let T' := T ∪ H.preimage (fun l : K.active => l.val) Subtype.val_injective.injOn
  choose X hX hχ htr using fun v =>
    hsel v (T'.image fun l => K.label l v) (V v)
  obtain ⟨Y, hY, _⟩ := hp.families X
  have hbound := hc X Y hY hX
  have hrow (l : K.active) (hl : l ∈ T') :
      E.character l.val Y = K.entry o (K.label l) := by
    rw [hin.tensor X Y hY l, character, entry]
    exact Finset.prod_congr rfl fun v _ => hχ v _ (Finset.mem_image_of_mem _ hl)
  refine ⟨X, Y, hY, hbound,
    ⟨⟨X, hY⟩, ?_, fun l hl => hrow l (Finset.mem_union_left _ hl)⟩, htr⟩
  intro l
  by_cases ha : l ∈ K.active
  · by_cases h : l ∈ H
    · have h' : (⟨l, ha⟩ : K.active) ∈ T' :=
        Finset.mem_union_right _ (Finset.mem_preimage.mpr h)
      rw [contribution, dite_eq_left ha, term]
      exact congrArg (fun z => (E.c l : ℂ) * z) (hrow ⟨l, ha⟩ h')
    · have hu : l ∉ U := fun hl => h (Finset.mem_union_left _ hl)
      have hz : K.contribution o l = 0 := by
        by_contra hn
        exact h (Finset.mem_union_right _ ((hp.support o).mem_toFinset.mpr hn))
      rw [hU Y hbound l hu, hz]
  · rw [term, hin.ramified X Y hY l ha, mul_zero, contribution, dite_eq_right ha]

end FamilySystem.PositiveExpansion.Localization

theorem supplementarySections : SupplementarySectionsStatement.{u,i,r,k,z,j,p,w,t,y} :=
  ⟨fun R => R.select, fun K => K.select⟩

end Langlands.Stabilization.Global
