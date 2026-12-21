import Langlands.Endoscopy.Real.ProductRealMoment
import Langlands.Representation.RealReductive.CompactCartanReflectionList

/-! # Recovering the coroot coordinates by root reflections -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}

local notation "T" => (𝔥 →ₗ[ℝ] ℂ)

variable (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)

include hI ht hP in
/-- The moment contracted with the coroot functional is anti-invariant
under the associated reflection. -/
theorem reflect_moment {α : T} (ha : R.IsRoot 𝔥 α) :
    R.compactCartanReflectWeight α (rootMoment P (R.compactCartanCorootEvaluation α)) =
      -rootMoment P (R.compactCartanCorootEvaluation α) := by
  let E := R.compactCartanCorootEvaluation α
  let S := R.compactCartanReflectWeight α
  let Q := P ∪ P.image Neg.neg
  have hQ (β : T) : β ∈ Q ↔ R.IsRoot 𝔥 β := by
    change β ∈ Q ↔ R.IsCartanRoot 𝔥 β
    rw [hP.1, Finset.mem_union, Finset.mem_image]
    exact or_congr Iff.rfl ⟨fun ⟨γ,hγ,e⟩ => by rw [← e, neg_neg]; exact hγ,
      fun hn => ⟨-β, hn, neg_neg β⟩⟩
  have hd : Disjoint P (P.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro β hb hn
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hn
    exact hP.2.1 γ hγ hb
  have hdbl : rootMoment Q E = (2 : ℝ) • rootMoment P E := by
    rw [rootMoment, Finset.sum_union hd, Finset.sum_image neg_injective.injOn, two_smul]
    simp only [map_neg, neg_smul, smul_neg, neg_neg, rootMoment]
  have hS (β : T) (hb : β ∈ Q) : S β ∈ Q :=
    (hQ _).mpr (R.isRoot_compactCartanReflectWeight hI ht ha ((hQ _).mp hb))
  have hi (β : T) (_ : β ∈ Q) : S (S β) = β := R.compactCartanReflectWeight_involutive ht ha β
  have he : S (rootMoment Q E) = -rootMoment Q E := by
    rw [rootMoment, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun β _ => S β) (fun β _ => S β) hS hS hi hi ?_
    intro β _
    rw [map_smul, show E (S β) = -E β from R.compactCartanCorootEvaluation_reflectWeight ht ha β,
      neg_smul, neg_neg]
  rw [hdbl, map_smul, ← smul_neg] at he
  exact (smul_right_inj (two_ne_zero : (2 : ℝ) ≠ 0)).mp he

/-- The vector of entries of a coroot in the coordinate basis. -/
def corootEntry (j : Index s) (r : RootAt j) (i : Index s) : ℝ :=
  corootValue (fun l => if i = l then 1 else 0) j r

namespace Frame
variable (F : Frame R 𝔥 P s)

include hI ht hP in
private theorem parallel (j : Index s) (r : RootAt j) :
    ∃ b : ℝ, (∑ i, R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val (F.form i) • F.form i) =
      b • (F.index ⟨j,r⟩).val := by
  let α := (F.index ⟨j,r⟩).val
  let E := R.compactCartanCorootEvaluation α
  let M := ∑ i, E (F.form i) • F.form i
  have ha : R.IsRoot 𝔥 α := hP.isCartanRoot (F.index ⟨j,r⟩).property
  have he := reflect_moment hI ht hP ha
  rw [F.moment, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_neg] at he
  have hn : (momentFactor s : ℝ) ≠ 0 := by exact_mod_cast (momentFactor_pos j r).ne'
  have h : M - E M • α = -M := (smul_right_inj hn).mp he
  have h2 : (2 : ℝ) • M = E M • α := by
    rw [two_smul, ← sub_neg_eq_add, ← h, sub_sub_cancel]
  refine ⟨(2 : ℝ)⁻¹ * E M, ?_⟩
  rw [mul_smul, ← h2, inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]

private theorem coord_sum (j : Index s) (r : RootAt j) :
    ∃ c : ℝ, (F.index ⟨j,r⟩).val = c • ∑ i, corootEntry j r i • F.form i := by
  rcases r with a | ⟨i,_|_⟩
  · refine ⟨2, ?_⟩
    simp [F.long, corootEntry, corootValue, two_smul]
  · refine ⟨1, ?_⟩
    simp [F.minus, corootEntry, corootValue, sub_smul, Finset.sum_sub_distrib]
  · refine ⟨1, ?_⟩
    simp [F.plus, corootEntry, corootValue, add_smul, Finset.sum_add_distrib]

private theorem normalize (j : Index s) (r : RootAt j) (E : T →ₗ[ℝ] ℝ)
    (hn : E (F.index ⟨j,r⟩).val = 2) {b : ℝ}
    (h : ∀ i, E (F.form i) = b * corootEntry j r i) : b = 1 := by
  rcases r with a | ⟨i,t⟩
  · rw [F.long, map_add, h] at hn
    simp only [corootEntry, corootValue, ↓reduceIte, mul_one] at hn
    linarith
  · have hi : i.castLE j.isLt.le ≠ j := ne_of_lt i.isLt
    cases t
    · rw [F.minus, map_sub, h, h] at hn
      simp [corootEntry, corootValue, hi, Ne.symm hi] at hn
      linarith
    · rw [F.plus, map_add, h, h] at hn
      simp [corootEntry, corootValue, hi, Ne.symm hi] at hn
      linarith

include hI ht hP in
/-- The classical normalized coroot table follows from independent forms
and the full coordinate root list. -/
theorem standardCoroots (hind : LinearIndependent ℝ F.form) : F.StandardCoroots := by
  intro j r i
  obtain ⟨b,hb⟩ := F.parallel hI ht hP j r
  obtain ⟨c,hc⟩ := F.coord_sum j r
  let E := R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val
  have he : ∀ l, E (F.form l) = (b * c) * corootEntry j r l := by
    apply Fintype.linearIndependent_iffₛ.mp hind
    change (∑ l, R.compactCartanCorootEvaluation (F.index ⟨j,r⟩).val (F.form l) • F.form l) = _
    rw [hb, hc, ← mul_smul, Finset.smul_sum]
    simp only [mul_smul]
  have h1 := F.normalize j r E (R.compactCartanCorootEvaluation_self ht
    (hP.isCartanRoot (F.index ⟨j,r⟩).property)) he
  exact (he i).trans (by rw [h1, one_mul]; rfl)

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
