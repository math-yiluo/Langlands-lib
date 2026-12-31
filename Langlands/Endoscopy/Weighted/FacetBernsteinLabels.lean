import Langlands.Endoscopy.Weighted.FacetBernsteinCells
import Langlands.Endoscopy.Weighted.FacetHeckePresentation

/-! # The Bruhat label and its product rules -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Bernstein

open Nonstandard Shimura Shimura.LevelHecke

universe i x y r
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : CompactOpenLevel G}

/-- The Bruhat index is constant precisely on double cosets. -/
theorem exists_labels {W : Type*} [Group W] (L : W → G → Prop)
    (T : W → LevelHeckeAlgebra ℝ K.subgroup) (hT : ∀ n g, L n g → T n = doubleCoset K g)
    (hbr : ∀ x : G, ∃! n, ∃ g, L n g ∧ x ∈ DoubleCoset.doubleCoset g K.subgroup K.subgroup) :
    ∃ c : G → W, Labels K c ∧ (∀ n g, L n g → c g = n) ∧
      (∀ x, T (c x) = doubleCoset K x) ∧
      ∀ x, ∃ g, L (c x) g ∧ x ∈ DoubleCoset.doubleCoset g K.subgroup K.subgroup := by
  choose c hc using fun x => (hbr x).exists
  have ht (x : G) : T (c x) = doubleCoset K x := by
    obtain ⟨g, hg, hx⟩ := hc x
    rw [hT _ _ hg, doubleCoset_eq_iff, DoubleCoset.eq]
    exact DoubleCoset.mem_doubleCoset.mp hx
  refine ⟨c, ?_, fun n g hg => (hbr g).unique (hc g)
    ⟨g, hg, DoubleCoset.mem_doubleCoset_self _ _ _⟩, ht, hc⟩
  intro x y
  constructor
  · intro h
    apply DoubleCoset.mem_doubleCoset.mpr
    have he : (doubleCoset K y : LevelHeckeAlgebra ℝ K.subgroup) = doubleCoset K x := by
      rw [← ht, ← ht, h]
    rw [doubleCoset_eq_iff, DoubleCoset.eq] at he
    exact he
  · intro h
    obtain ⟨g, hg, hy⟩ := hc y
    rw [DoubleCoset.doubleCoset_eq_of_mem hy] at h
    exact (hbr x).unique (hc x) ⟨g, hg, h⟩

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ} {c : G → t.iwahoriWeyl v₀}

/-- The real specialization gives the two facts used for contraction: unique
intermediate cosets when lengths add and a finite set of possible right factors
when multiplying by any fixed double coset. -/
theorem Labels.product_rules (hc : Labels K c) (hs : Function.Surjective c)
    (φ : t.Hecke v₀ c₀ ℝ →ₐ[ℝ] LevelHeckeAlgebra ℝ K.subgroup)
    (hφ : ∀ x, φ (t.heckeBasis v₀ c₀ ℝ (c x)) = doubleCoset K x)
    (hzero : ∀ m n : t.iwahoriWeyl v₀, t.length c₀ n = 0 → t.length c₀ ↑(m * n) = t.length c₀ m)
    (hstep : ∀ n s : t.iwahoriWeyl v₀, t.IsReflection c₀ s →
      t.length c₀ ↑(n * s) = t.length c₀ n + 1 ∨ t.length c₀ n = t.length c₀ ↑(n * s) + 1)
    (hdesc : ∀ n : t.iwahoriWeyl v₀, 0 < t.length c₀ n →
      ∃ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s ∧ t.length c₀ n = t.length c₀ ↑(n * s) + 1) :
    (∀ x y, t.length c₀ ↑(c x * c y) = t.length c₀ (c x) + t.length c₀ (c y) →
      c (x * y) = c x * c y ∧ ∀ z, c z = c x → c (z⁻¹ * (x * y)) = c y → x⁻¹ * z ∈ K.subgroup) ∧
    (∀ n, ∃ F : Set (t.iwahoriWeyl v₀), F.Finite ∧
      ∀ x y, c y = n → ∃ m ∈ F, c (x * y) = c x * m) := by
  choose σ hσ using hs
  let T n := φ (t.heckeBasis v₀ c₀ ℝ n)
  let len := fun n : t.iwahoriWeyl v₀ => t.length c₀ n
  have hm : ∀ m n, len (m * n) = len m + len n → T m * T n = T (m * n) := by
    intro m n h
    unfold T
    rw [← map_mul, t.heckeBasis_mul v₀ c₀ ℝ m n h]
  have hr := hc.reduced (T := T) hσ hφ hm
  refine ⟨hr, hc.finite_right (len := len) hσ (fun x y h => (hr x y h).1) hzero
    (S := fun s => t.IsReflection c₀ s) ?_ ?_⟩
  · intro n hn
    obtain ⟨s, hs, he⟩ := hdesc n hn
    have hss : s * s = 1 := Subtype.ext hs.1
    refine ⟨n * s, s, hs, by rw [mul_assoc, hss, mul_one], ?_, ?_⟩
    · unfold len
      rw [he]
      exact Nat.lt_succ_self _
    · unfold len
      rw [hs.2.1, he]
  · intro x y hy
    apply hc.step (T := T) hσ hφ
    rcases hstep (c x) (c y) hy with h | h
    · exact ⟨1, 0, by rw [one_smul, zero_smul, add_zero]; exact hm _ _ (by
        unfold len
        rw [hy.2.1, h])⟩
    · refine ⟨t.param c₀ (c y), t.param c₀ (c y) - 1, ?_⟩
      unfold T
      rw [← map_mul, t.heckeBasis_mul_descent v₀ c₀ ℝ _ _ hy h, map_add, map_smul,
        map_smul, add_comm]
      rfl

end Langlands.Endoscopy.Weighted.Facet.Bernstein
