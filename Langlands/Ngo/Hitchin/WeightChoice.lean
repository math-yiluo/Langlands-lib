import Langlands.AlgebraicGeometry.PositiveSupport
import Langlands.Ngo.DeltaStrata

/-! # Independence of the local weights in a finite sum formula -/

open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry
universe u

namespace Langlands.Ngo.Hitchin

/-- If every choice of local values gives the same sum over each finite set
containing `B`, then all local values are determined and vanish off `B`. -/
theorem weight_of_finite_sums {ι : Type*} {δ : ℕ} (P : ι → ℕ → Prop)
    (hp : ∀ x, ∃ n, P x n) (B : Finset ι)
    (hsum : ∀ S : Finset ι, B ⊆ S → ∀ f : ι → ℕ, (∀ x, P x (f x)) →
      δ = ∑ x : S, f x) :
    ∃ w : ι → ℕ, (∃ S : Finset ι, (∀ x, x ∈ S ↔ 0 < w x) ∧ δ = ∑ x ∈ S, w x) ∧
      ∀ x n, P x n → w x = n := by
  classical
  choose w hw using hp
  have h (S : Finset ι) (hs : B ⊆ S) (f : ι → ℕ) (hf : ∀ x, P x (f x)) :
      δ = ∑ x ∈ S, f x :=
    (hsum S hs f hf).trans (Finset.sum_coe_sort S f)
  have hB := h B (Finset.Subset.refl B) w hw
  have hzero (x : ι) (hx : x ∉ B) : w x = 0 := by
    have eq := h (insert x B) (Finset.subset_insert _ _) w hw
    rw [Finset.sum_insert hx, ← hB] at eq
    exact Nat.add_right_cancel (eq.symm.trans (Nat.zero_add δ).symm)
  refine ⟨w, ⟨B.filter (fun x => 0 < w x), ?_, ?_⟩, ?_⟩
  · intro x
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hx =>
      ⟨Classical.byContradiction fun hn => (Nat.ne_of_gt hx) (hzero x hn), hx⟩⟩
  · refine hB.trans (Finset.sum_subset (Finset.filter_subset _ B) ?_).symm
    intro x hx hnot
    exact Nat.eq_zero_of_not_pos fun hp' => hnot (Finset.mem_filter.mpr ⟨hx, hp'⟩)
  · intro x n hn
    let S := insert x B
    have hx : x ∈ S := Finset.mem_insert_self _ _
    have hs : B ⊆ S := Finset.subset_insert _ _
    let f := Function.update w x n
    have hf (y : ι) : P y (f y) := by
      by_cases hy : y = x
      · subst y
        simpa only [f, Function.update_self] using hn
      · simpa only [f, Function.update_of_ne hy] using hw y
    have eq := (h S hs w hw).symm.trans (h S hs f hf)
    have he : ∑ y ∈ S.erase x, f y = ∑ y ∈ S.erase x, w y :=
      Finset.sum_congr rfl fun y hy => Function.update_of_ne (Finset.mem_erase.mp hy).1 _ _
    rw [← Finset.sum_erase_add S w hx, ← Finset.sum_erase_add S f hx, he] at eq
    simpa only [f, Function.update_self] using Nat.add_left_cancel eq

/-- The local values in a finite sum formula on every geometric fibre form
a geometric weight, including at points outside the positive support. -/
theorem geometricWeight_of_finite_sums {Y : Scheme.{u}} {X U : Over Y}
    (Δ : GeometricDeltaFunction U.left)
    (P : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      (Over.mk (b ≫ U.hom) ⟶ X) → ℕ → Prop)
    (hp : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      ∀ x, ∃ n, P Ω b x n)
    (hsum : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      ∃ B : Finset (Over.mk (b ≫ U.hom) ⟶ X), ∀ S : Finset (Over.mk (b ≫ U.hom) ⟶ X),
      B ⊆ S → ∀ f : (Over.mk (b ≫ U.hom) ⟶ X) → ℕ, (∀ x, P Ω b x (f x)) →
      Δ Ω b = ∑ x : S, f x) :
    ∃ W : GeometricWeight X U,
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
        ∃ S : Finset (Over.mk (b ≫ U.hom) ⟶ X),
          (∀ x, x ∈ S ↔ 0 < W Ω b x) ∧ Δ Ω b = ∑ x ∈ S, W Ω b x) ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
        ∀ x n, P Ω b x n → W Ω b x = n := by
  have hw (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left) :=
    weight_of_finite_sums (P Ω b) (hp Ω b) (hsum Ω b).choose (hsum Ω b).choose_spec
  exact ⟨fun Ω _k _c b => (hw Ω b).choose, fun Ω _k _c b => (hw Ω b).choose_spec.1,
    fun Ω _k _c b => (hw Ω b).choose_spec.2⟩

end Langlands.Ngo.Hitchin
