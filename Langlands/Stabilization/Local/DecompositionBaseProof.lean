import Langlands.Stabilization.Local.DecompositionBase
import Langlands.ClassFieldTheory.Global.IdeleLocalInjectivity
import Langlands.Global.AdelicFunctoriality.FinitePlaceDegreeTransfer

/-! # The chosen place over the fixed field of its stabilizer -/

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global
open scoped NumberField NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.DecompositionBase

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E]

private theorem finite_unique (v : FinitePlace F) (w : FinitePlacesAbove E v)
    (t : FinitePlace (decompositionField v w.val)) [w.val.asIdeal.LiesOver t.asIdeal] :
    Subsingleton (FinitePlacesAbove E t) := by
  have h (q : FinitePlacesAbove E t) : q.val = w.val := by
    obtain ⟨g, hg⟩ := exists_finitePlaceEquiv_eq t w.val q.val
    rw [← hg]
    exact (mem_range_decompositionHom_iff v w.val (g.restrictScalars F)).mp
      ⟨_, decompositionHom_decompositionEquiv_symm v w.val g⟩
  exact ⟨fun q r => Subtype.ext ((h q).trans (h r).symm)⟩

private theorem finite_degree (v : FinitePlace F) (w : FinitePlacesAbove E v)
    (t : FinitePlacesAbove (decompositionField v w.val) v)
    [w.val.asIdeal.LiesOver t.val.asIdeal] :
    Module.finrank (FiniteCompletion F v)
      (FiniteCompletion (decompositionField v w.val) t.val) = 1 := by
  classical
  let K := decompositionField v w.val
  have := finite_unique v w t.val
  have ht := finiteLocalDegree_sum (L := E) t.val
  rw [Fintype.sum_eq_single (⟨w.val, inferInstance⟩ : FinitePlacesAbove E t.val)
    fun _ hne => (hne (Subsingleton.elim _ _)).elim] at ht
  have : IsGalois (FiniteCompletion F v) (FiniteCompletion E w.val) :=
    isGalois_adicCompletion v w.val
  have hv : Module.finrank (FiniteCompletion F v) (FiniteCompletion E w.val) =
      Module.finrank K E := by
    rw [finrank_decompositionField_eq_card]
    exact (IsGalois.card_aut_eq_finrank _ _).symm
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := E))
  rw [one_mul]
  conv => lhs; rhs; rw [← ht]
  rw [localDegree_eq, localDegree_eq]
  rw [localDegree_eq, Ideal.ramificationIdx_tower (R := 𝓞 F) t.val.asIdeal w.val.asIdeal,
    Ideal.inertiaDeg_tower (R := 𝓞 F) t.val.asIdeal w.val.asIdeal] at hv
  rw [← hv]
  ac_rfl

private theorem infinite_unique (w : InfinitePlace E)
    (t : InfinitePlace (IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[F] E) w)))
    [w.LiesOver t] : Subsingleton (InfinitePlacesAbove E t) := by
  let H := MulAction.stabilizer (E ≃ₐ[F] E) w
  have h (q : InfinitePlacesAbove E t) : q.val = w := by
    obtain ⟨g, hg⟩ := NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
      ((NumberField.InfinitePlace.LiesOver.comap_eq w t).trans
        (NumberField.InfinitePlace.LiesOver.comap_eq q.val t).symm)
    rw [← hg]
    exact MulAction.mem_stabilizer_iff.mp ((IntermediateField.subgroupEquivAlgEquiv H).symm g).2
  exact ⟨fun q r => Subtype.ext ((h q).trans (h r).symm)⟩

private theorem infinite_degree (v : InfinitePlace F) (w : InfinitePlacesAbove E v)
    (t : InfinitePlacesAbove
      (IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[F] E) w.val)) v)
    [w.val.LiesOver t.val] : Module.finrank v.Completion t.val.Completion = 1 := by
  classical
  let H := MulAction.stabilizer (E ≃ₐ[F] E) w.val
  let K := IntermediateField.fixedField H
  have := infinite_unique (F := F) w.val t.val
  have ht := infiniteLocalDegree_sum (L := E) t.val
  rw [Fintype.sum_eq_single (⟨w.val, inferInstance⟩ : InfinitePlacesAbove E t.val)
    fun _ hne => (hne (Subsingleton.elim _ _)).elim] at ht
  have hv : Module.finrank v.Completion w.val.Completion = Module.finrank K E := by
    rw [IntermediateField.finrank_fixedField_eq_card, NumberField.InfinitePlace.card_stabilizer]
    split
    · exact NumberField.InfinitePlace.IsUnramified.finrank_eq_one v ‹_›
    · exact NumberField.InfinitePlace.IsRamified.finrank_eq_two v ‹_›
  have hv' := NumberField.InfinitePlace.mult_mul_finrank v w.val
  have ht' := NumberField.InfinitePlace.mult_mul_finrank t.val w.val
  rw [hv] at hv'
  rw [ht] at ht'
  have he := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := E))
    (ht'.trans hv'.symm)
  apply Nat.eq_of_mul_eq_mul_left (NumberField.InfinitePlace.mult_pos (w := v))
  rw [NumberField.InfinitePlace.mult_mul_finrank, he, mul_one]

/-- Restrict the place to its decomposition field. -/
theorem restrict : Statement.{u} := by
  intro F E _ _ _ _ _ _
  constructor
  · intro v w
    let K := decompositionField v w.val
    let t := IsDedekindDomain.HeightOneSpectrum.under (𝓞 K) w.val
    have hwt : w.val.asIdeal.LiesOver t.asIdeal := by
      change w.val.asIdeal.LiesOver (w.val.asIdeal.under (𝓞 K))
      infer_instance
    have htv : t.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot w.val.asIdeal _ _
    refine ⟨⟨t, htv⟩, hwt, ?_, finite_unique v w t⟩
    exact (Module.nonempty_algEquiv_iff_finrank_eq_one.mpr
      (finite_degree v w ⟨t, htv⟩)).map AlgEquiv.symm
  · intro v w
    let K := IntermediateField.fixedField (MulAction.stabilizer (E ≃ₐ[F] E) w.val)
    let t := w.val.comap (algebraMap K E)
    have hwt : w.val.LiesOver t := ⟨rfl⟩
    have htv : t.LiesOver v := by
      have he : t.comap (algebraMap F K) = v := by
        unfold t
        rw [← NumberField.InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq,
          NumberField.InfinitePlace.LiesOver.comap_eq w.val v]
      exact ⟨congrArg Subtype.val he⟩
    refine ⟨⟨t, htv⟩, hwt, ?_, infinite_unique (F := F) w.val t⟩
    exact (Module.nonempty_algEquiv_iff_finrank_eq_one.mpr
      (infinite_degree v w ⟨t, htv⟩)).map AlgEquiv.symm

end Langlands.Stabilization.Local.DecompositionBase
