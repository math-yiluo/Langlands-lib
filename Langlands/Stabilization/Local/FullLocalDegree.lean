import Langlands.Stabilization.Local.GoodExtension
import Langlands.Global.AdelicFunctoriality.FinitePlaceDegreeTransfer

/-! # Preservation of full local degree in a split tower -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.GoodExtension

universe u

private theorem unique_of_sum {ι : Type*} [Fintype ι] {d e : ℕ} (he : 0 < e)
    (hed : e ≤ d) {f : ι → ℕ} (hsum : ∑ i, f i = e) (hf : ∀ i, d ≤ f i) :
    e = d ∧ Subsingleton ι := by
  have h : Fintype.card ι * d ≤ e := by
    rw [← hsum]
    simpa using (Finset.sum_le_sum fun (i : ι) (_ : i ∈ Finset.univ) => hf i)
  have ht : Subsingleton ι := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    apply Nat.le_of_mul_le_mul_right _ (he.trans_le hed)
    rw [one_mul]
    exact h.trans hed
  have hn : Nonempty ι := by
    by_contra! h0
    simp at hsum
    omega
  obtain ⟨i⟩ := hn
  have hi : f i = e := by
    rw [Fintype.sum_eq_single i fun _ hne => (hne (Subsingleton.elim _ _)).elim] at hsum
    exact hsum
  exact ⟨hed.antisymm (hi ▸ hf i), ht⟩

variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
  [NumberField F] [NumberField E] [NumberField K] [NumberField L]
  [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [Algebra K L]
  [IsScalarTower F E L] [IsScalarTower F K L]

private theorem finite_tower (v : FinitePlace F) (w : FinitePlace K) (q : FinitePlace L)
    [w.asIdeal.LiesOver v.asIdeal] [q.asIdeal.LiesOver w.asIdeal] [q.asIdeal.LiesOver v.asIdeal] :
    Module.finrank (FiniteCompletion F v) (FiniteCompletion L q) =
      Module.finrank (FiniteCompletion F v) (FiniteCompletion K w) *
      Module.finrank (FiniteCompletion K w) (FiniteCompletion L q) := by
  rw [localDegree_eq v q, localDegree_eq v w, localDegree_eq w q,
    Ideal.ramificationIdx_tower (R := 𝓞 F) w.asIdeal q.asIdeal,
    Ideal.inertiaDeg_tower (R := 𝓞 F) w.asIdeal q.asIdeal]
  ac_rfl

/-- In towers `F ⊂ E ⊂ L` and `F ⊂ K ⊂ L` with `[L : K] ≤ [E : F]`, if a finite place
`v` of `F` has a single prolongation to `E` and `w ∣ v` in `K` has `K_w ≃ F_v` over `F_v`,
then `[L : K] = [E : F]` and `w` has a single prolongation to `L`. -/
theorem finite_full (bound : Module.finrank K L ≤ Module.finrank F E)
    (v : FinitePlace F) (hv : Subsingleton (FinitePlacesAbove E v))
    (w : FinitePlacesAbove K v)
    (hw : Nonempty (FiniteCompletion K w.val ≃ₐ[FiniteCompletion F v] FiniteCompletion F v)) :
    Module.finrank K L = Module.finrank F E ∧ Subsingleton (FinitePlacesAbove L w.val) := by
  apply unique_of_sum Module.finrank_pos bound (finiteLocalDegree_sum w.val)
  intro q
  let t := IsDedekindDomain.HeightOneSpectrum.under (𝓞 E) q.val
  have hq : q.val.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans _ w.val.asIdeal _
  have hqt : q.val.asIdeal.LiesOver t.asIdeal := by
    change q.val.asIdeal.LiesOver (q.val.asIdeal.under (𝓞 E))
    infer_instance
  have ht : t.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot q.val.asIdeal _ _
  have he := finiteLocalDegree_sum (L := E) v
  rw [Fintype.sum_eq_single (⟨t, ht⟩ : FinitePlacesAbove E v)
    fun _ hne => (hne (Subsingleton.elim _ _)).elim] at he
  have hdeg := Nat.le_of_dvd Module.finrank_pos (localDegree_dvd_localDegree v t q.val)
  rw [finite_tower v w.val q.val, hw.some.toLinearEquiv.finrank_eq, Module.finrank_self,
    one_mul] at hdeg
  exact he.symm.le.trans hdeg

/-- The version of `finite_full` for an infinite place `v` of `F`. -/
theorem infinite_full (bound : Module.finrank K L ≤ Module.finrank F E)
    (v : InfinitePlace F) (hv : Subsingleton (InfinitePlacesAbove E v))
    (w : InfinitePlacesAbove K v)
    (hw : Nonempty (InfiniteCompletion K w.val ≃ₐ[InfiniteCompletion F v] InfiniteCompletion F v)) :
    Module.finrank K L = Module.finrank F E ∧ Subsingleton (InfinitePlacesAbove L w.val) := by
  apply unique_of_sum Module.finrank_pos bound (infiniteLocalDegree_sum w.val)
  intro q
  let t := q.val.comap (algebraMap E L)
  have heq : t.comap (algebraMap F E) = v := by
    unfold t
    rw [← NumberField.InfinitePlace.comap_comp,
      ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq F K L,
      NumberField.InfinitePlace.comap_comp,
      NumberField.InfinitePlace.LiesOver.comap_eq q.val w.val,
      NumberField.InfinitePlace.LiesOver.comap_eq w.val v]
  have ht : t.LiesOver v := ⟨congrArg Subtype.val heq⟩
  have hqt : q.val.LiesOver t := ⟨rfl⟩
  have he := infiniteLocalDegree_sum (L := E) v
  rw [Fintype.sum_eq_single (⟨t, ht⟩ : InfinitePlacesAbove E v)
    fun _ hne => (hne (Subsingleton.elim _ _)).elim] at he
  have hw' := NumberField.InfinitePlace.mult_mul_finrank v w.val
  rw [hw.some.toLinearEquiv.finrank_eq, Module.finrank_self, mul_one] at hw'
  apply Nat.le_of_mul_le_mul_left _ (NumberField.InfinitePlace.mult_pos (w := v))
  rw [← he, NumberField.InfinitePlace.mult_mul_finrank, hw',
    NumberField.InfinitePlace.mult_mul_finrank]
  exact Nat.le_of_dvd NumberField.InfinitePlace.mult_pos
    (Dvd.intro _ (NumberField.InfinitePlace.mult_mul_finrank t q.val))

end Langlands.Stabilization.Local.GoodExtension
