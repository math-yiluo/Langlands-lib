import Langlands.Stabilization.Local.LocalSubfield
import Langlands.Global.Arithmetic.HarrisProposition48CompletionComparison

/-! # Descent of subfields at a place of full local degree -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.Harris Langlands.Global.Harris.MackeyCompletion
open scoped NumberField NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.LocalSubfield

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private theorem finite_mem [IsGalois F E] (v : FinitePlace F) (w : FinitePlacesAbove E v)
    (h : HasUniquePlaceAbove E v) (K : IntermediateField F E) (x : E) :
    x ∈ Set.range (algebraMap K E) ↔
      algebraMap E (FiniteCompletion E w.val) x ∈ completedField v w.val K := by
  have : IsGalois (FiniteCompletion F v) (FiniteCompletion E w.val) :=
    isGalois_adicCompletion v w.val
  have hr : x ∈ Set.range (algebraMap K E) ↔ x ∈ K :=
    ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hr]
  conv => lhs; rw [← IsGalois.fixedField_fixingSubgroup K]
  conv => rhs; rw [← IsGalois.fixedField_fixingSubgroup (completedField v w.val K)]
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff,
    fixingSubgroup_completedField v w.val h K]
  constructor
  · intro hx g hg
    rw [← autEquiv_apply v w.val h, hx (autEquiv v w.val h g) hg]
  · intro hx g hg
    obtain ⟨s, rfl⟩ := (autEquiv v w.val h).surjective g
    apply (algebraMap E (FiniteCompletion E w.val)).injective
    rw [autEquiv_apply v w.val h]
    exact hx s hg

private theorem infinite_mem (v : InfinitePlace F) (w : InfinitePlacesAbove E v)
    (hp : (Module.finrank F E).Prime) (S : IntermediateField v.Completion w.val.Completion)
    (hs : S ≠ ⊤) (x : E) :
    x ∈ Set.range (algebraMap F E) ↔ algebraMap E w.val.Completion x ∈ S := by
  classical
  have : IsScalarTower F E w.val.Completion := .of_algebraMap_eq fun _ => rfl
  let K := (S.restrictScalars F).comap (IsScalarTower.toAlgHom F E w.val.Completion)
  have hk : K ≠ ⊤ := by
    intro he
    have hh (y : E) : algebraMap E w.val.Completion y ∈ S :=
      show y ∈ K from he.symm ▸ IntermediateField.mem_top
    apply hs
    refine top_unique fun z _ => ?_
    obtain ⟨a, ha⟩ := infiniteTensorMap_surjective (L := E) v (Pi.single w z)
    have haz : infiniteTensorMap v a w = z := by rw [ha, Pi.single_eq_same]
    rw [← haz]
    clear ha haz
    induction a using TensorProduct.inductionOn with
    | tmul c y =>
      rw [infiniteTensorMap_tmul]
      exact S.mul_mem (S.algebraMap_mem c) (hh y)
    | add a b ha hb =>
      rw [map_add, Pi.add_apply]
      exact S.add_mem ha hb
  have he := ((IntermediateField.isSimpleOrder_of_finrank_prime F E hp).eq_bot_or_eq_top
    K).resolve_right hk
  change x ∈ Set.range (algebraMap F E) ↔ x ∈ K
  rw [he, IntermediateField.mem_bot]

private theorem infinite_self (v : InfinitePlace F) :
    Subsingleton (InfinitePlacesAbove F v) := by
  have ht (t : InfinitePlacesAbove F v) : t.val = v :=
    NumberField.InfinitePlace.LiesOver.comap_eq t.val v
  exact ⟨fun s t => Subtype.ext ((ht s).trans (ht t).symm)⟩

private theorem infinite_bot (v : InfinitePlace F) (w : InfinitePlacesAbove E v)
    (t : InfinitePlacesAbove F v) :
    ∃ e : t.val.Completion ≃ₐ[v.Completion]
      (⊥ : IntermediateField v.Completion w.val.Completion),
      ∀ x : F, (e (algebraMap F t.val.Completion x) : w.val.Completion) =
        algebraMap E w.val.Completion (algebraMap F E x) := by
  have := infinite_self v
  have ht := infiniteLocalDegree_sum (L := F) v
  rw [Fintype.sum_eq_single t fun _ hne => (hne (Subsingleton.elim _ _)).elim,
    Module.finrank_self] at ht
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr ht
  refine ⟨e.symm.trans (IntermediateField.botEquiv _ _).symm, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply F v.Completion t.val.Completion, AlgEquiv.commutes]
  change algebraMap v.Completion w.val.Completion (algebraMap F v.Completion x) = _
  exact NumberField.LiesOver.completionMap_coe v w.val (WithAbs.toAbs v.1 x)

set_option maxHeartbeats 1000000 in
/-- Descend the prescribed Galois subfield and identify its global elements. -/
theorem descend : Statement.{u} := by
  classical
  intro F E _ _ _ _ _ _
  constructor
  · intro v w hu S hS
    have h : HasUniquePlaceAbove E v := fun a b ha hb =>
      congrArg Subtype.val (hu.elim (⟨a, ha⟩ : FinitePlacesAbove E v) ⟨b, hb⟩)
    obtain ⟨K, hK⟩ := (intermediateFieldEquiv v w.val h).surjective S
    change completedField v w.val K = S at hK
    subst S
    let t := w.val.under (𝓞 K)
    have ht := under_liesOver v w.val K
    have hwt : w.val.asIdeal.LiesOver t.asIdeal := by
      change w.val.asIdeal.LiesOver (w.val.asIdeal.under (𝓞 K))
      infer_instance
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (isGalois_completedField_iff v w.val h K).mp hS, ⟨t, ht⟩, hwt,
      finitePlacesAbove_subsingleton v h, (finrank_completedField v w.val h K).symm,
      finite_mem v w h K, ?_⟩
    exact ⟨(IsScalarTower.toAlgHom (FiniteCompletion F v) (FiniteCompletion K t)
      (FiniteCompletion E w.val)).equivFieldRange,
      FiniteExtension.completionMap_coe t w.val⟩
  · intro v w hu S _
    have hd := infiniteLocalDegree_sum (L := E) v
    rw [Fintype.sum_eq_single w fun _ hne => (hne (hu.elim _ _)).elim] at hd
    by_cases he : S = ⊤
    · subst S
      refine ⟨E, inferInstance, inferInstance, inferInstance, Algebra.id E, inferInstance,
        inferInstance, w, ⟨rfl⟩, hu, ?_, ?_, IntermediateField.topEquiv.symm, fun _ => rfl⟩
      · exact hd.symm.trans IntermediateField.topEquiv.symm.toLinearEquiv.finrank_eq
      · exact fun x => ⟨fun _ => IntermediateField.mem_top, fun _ => ⟨x, rfl⟩⟩
    have h2 : Module.finrank v.Completion w.val.Completion = 2 := by
      by_cases hr : w.val.IsUnramified F
      · have hbot := IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr
          (NumberField.InfinitePlace.IsUnramified.finrank_eq_one v hr)
        exact (he (top_unique (hbot ▸ (bot_le : ⊥ ≤ S)))).elim
      exact NumberField.InfinitePlace.IsRamified.finrank_eq_two v hr
    have hp : (Module.finrank v.Completion w.val.Completion).Prime := h2.symm ▸ Nat.prime_two
    have hb := ((IntermediateField.isSimpleOrder_of_finrank_prime _ _ hp).eq_bot_or_eq_top
      S).resolve_right he
    subst S
    let t : InfinitePlacesAbove F v := ⟨v, ⟨rfl⟩⟩
    refine ⟨F, inferInstance, inferInstance, Algebra.id F, inferInstance, inferInstance,
      inferInstance, t, w.property, infinite_self v, ?_, infinite_mem v w (hd ▸ hp) _ he,
      infinite_bot v w t⟩
    rw [Module.finrank_self, IntermediateField.finrank_bot]

end Langlands.Stabilization.Local.LocalSubfield
