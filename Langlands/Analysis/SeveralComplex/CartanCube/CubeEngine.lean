import Langlands.Analysis.SeveralComplex.CartanCube.SlabEngine
import Langlands.Analysis.SeveralComplex.CartanCube.AnalyticCut

/-! # Cartan's Theorems A' and B near closed cubes

For a coherent sheaf `F` of modules over the sheaf of holomorphic functions on an open set
`Y ⊆ σ → ℂ` and a closed cube `Q ⊆ Y`:

* (Theorem A') finitely many sections over an open neighbourhood of `Q` generate `F` there;
* (Theorem B, degree-one form) for every finite family `ν` generating `F` over an open
  neighbourhood `U` of `Q`, every section over `U` is a combination of `ν` with holomorphic
  coefficients over some open neighbourhood of `Q`.

This is `cube_engine`. The proof is by induction on the number `Q.dim` of non-degenerate real
directions of `Q` (the real and imaginary parts of the coordinates in which the cube has positive
width). A cube of dimension zero is a point, where both statements are the definitions of local
finite generation and of generation. A cube of positive dimension is the union of the slabs of
one non-degenerate direction (`Cube.reSlab`, `Cube.imSlab`); these form a slab family
(`Cube.reSlabFamily`, `Cube.imSlabFamily`) whose slices have smaller dimension, and the
induction step is `SlabFamily.engine`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open Set TopologicalSpace

namespace Cube

variable {σ : Type} [DecidableEq σ] (Q : Cube σ) (j : σ)

/-! ### Slabs in a real direction -/

/-- The cube obtained from `Q` by replacing the interval of `re z_j` by `[u, max u v]`. It is
the slab of `Q` between these levels when `[u, max u v]` lies within `[re (Q.lo j), re (Q.hi j)]`;
otherwise it need not be contained in `Q`. -/
def reSlab (u v : ℝ) : Cube σ where
  lo := Function.update Q.lo j ⟨u, (Q.lo j).im⟩
  hi := Function.update Q.hi j ⟨max u v, (Q.hi j).im⟩
  re_le k := by
    by_cases hk : k = j
    · subst hk; simp
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.im_le k
    · simpa [Function.update_of_ne hk] using Q.im_le k

/-- The cube obtained from `Q` by replacing the interval of `im z_j` by `[u, max u v]`. It is
the slab of `Q` between these levels when `[u, max u v]` lies within `[im (Q.lo j), im (Q.hi j)]`;
otherwise it need not be contained in `Q`. -/
def imSlab (u v : ℝ) : Cube σ where
  lo := Function.update Q.lo j ⟨(Q.lo j).re, u⟩
  hi := Function.update Q.hi j ⟨(Q.hi j).re, max u v⟩
  re_le k := by
    by_cases hk : k = j
    · subst hk; simpa using Q.re_le k
    · simpa [Function.update_of_ne hk] using Q.re_le k
  im_le k := by
    by_cases hk : k = j
    · subst hk; simp
    · simpa [Function.update_of_ne hk] using Q.im_le k

variable {Q j}

theorem mem_toSet_reSlab {u v : ℝ} {z : σ → ℂ} :
    z ∈ (Q.reSlab j u v).toSet ↔ (∀ k, k ≠ j → (Q.lo k).re ≤ (z k).re ∧
      (z k).re ≤ (Q.hi k).re ∧ (Q.lo k).im ≤ (z k).im ∧ (z k).im ≤ (Q.hi k).im) ∧
      (u ≤ (z j).re ∧ (z j).re ≤ max u v ∧ (Q.lo j).im ≤ (z j).im ∧ (z j).im ≤ (Q.hi j).im) := by
  constructor
  · intro hz
    refine ⟨fun k hk => ?_, ?_⟩
    · simpa [reSlab, Function.update_of_ne hk] using hz k
    · simpa [reSlab] using hz j
  · rintro ⟨h, hj⟩ k
    by_cases hk : k = j
    · subst hk; simpa [reSlab] using hj
    · simpa [reSlab, Function.update_of_ne hk] using h k hk

theorem mem_toSet_imSlab {u v : ℝ} {z : σ → ℂ} :
    z ∈ (Q.imSlab j u v).toSet ↔ (∀ k, k ≠ j → (Q.lo k).re ≤ (z k).re ∧
      (z k).re ≤ (Q.hi k).re ∧ (Q.lo k).im ≤ (z k).im ∧ (z k).im ≤ (Q.hi k).im) ∧
      ((Q.lo j).re ≤ (z j).re ∧ (z j).re ≤ (Q.hi j).re ∧ u ≤ (z j).im ∧ (z j).im ≤ max u v) := by
  constructor
  · intro hz
    refine ⟨fun k hk => ?_, ?_⟩
    · simpa [imSlab, Function.update_of_ne hk] using hz k
    · simpa [imSlab] using hz j
  · rintro ⟨h, hj⟩ k
    by_cases hk : k = j
    · subst hk; simpa [imSlab] using hj
    · simpa [imSlab, Function.update_of_ne hk] using h k hk

theorem toSet_reSlab_lo_hi :
    (Q.reSlab j (Q.lo j).re (Q.hi j).re).toSet = Q.toSet := by
  ext z
  rw [mem_toSet_reSlab, max_eq_right (Q.re_le j)]
  constructor
  · rintro ⟨h, hj⟩ k
    by_cases hk : k = j
    · subst hk; exact hj
    · exact h k hk
  · intro hz
    exact ⟨fun k _ => hz k, hz j⟩

theorem toSet_imSlab_lo_hi :
    (Q.imSlab j (Q.lo j).im (Q.hi j).im).toSet = Q.toSet := by
  ext z
  rw [mem_toSet_imSlab, max_eq_right (Q.im_le j)]
  constructor
  · rintro ⟨h, hj⟩ k
    by_cases hk : k = j
    · subst hk; exact hj
    · exact h k hk
  · intro hz
    exact ⟨fun k _ => hz k, hz j⟩

theorem reSlab_union {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    (Q.reSlab j u v).toSet ∪ (Q.reSlab j v w).toSet = (Q.reSlab j u w).toSet := by
  ext z
  simp only [mem_union, mem_toSet_reSlab, max_eq_right huv, max_eq_right hvw,
    max_eq_right (huv.trans hvw)]
  constructor
  · rintro (⟨h, h1, h2, h3, h4⟩ | ⟨h, h1, h2, h3, h4⟩)
    · exact ⟨h, h1, h2.trans hvw, h3, h4⟩
    · exact ⟨h, huv.trans h1, h2, h3, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    rcases le_total (z j).re v with hv | hv
    · exact Or.inl ⟨h, h1, hv, h3, h4⟩
    · exact Or.inr ⟨h, hv, h2, h3, h4⟩

theorem imSlab_union {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    (Q.imSlab j u v).toSet ∪ (Q.imSlab j v w).toSet = (Q.imSlab j u w).toSet := by
  ext z
  simp only [mem_union, mem_toSet_imSlab, max_eq_right huv, max_eq_right hvw,
    max_eq_right (huv.trans hvw)]
  constructor
  · rintro (⟨h, h1, h2, h3, h4⟩ | ⟨h, h1, h2, h3, h4⟩)
    · exact ⟨h, h1, h2, h3, h4.trans hvw⟩
    · exact ⟨h, h1, h2, huv.trans h3, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    rcases le_total (z j).im v with hv | hv
    · exact Or.inl ⟨h, h1, h2, h3, hv⟩
    · exact Or.inr ⟨h, h1, h2, hv, h4⟩

theorem reSlab_inter {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    (Q.reSlab j u v).toSet ∩ (Q.reSlab j v w).toSet = (Q.reSlab j v v).toSet := by
  ext z
  simp only [mem_inter_iff, mem_toSet_reSlab, max_eq_right huv, max_eq_right hvw, max_self]
  constructor
  · rintro ⟨⟨h, h1, h2, h3, h4⟩, -, h1', -, -, -⟩
    exact ⟨h, h1', h2, h3, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h, huv.trans h1, h2, h3, h4⟩, h, h1, h2.trans hvw, h3, h4⟩

theorem imSlab_inter {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    (Q.imSlab j u v).toSet ∩ (Q.imSlab j v w).toSet = (Q.imSlab j v v).toSet := by
  ext z
  simp only [mem_inter_iff, mem_toSet_imSlab, max_eq_right huv, max_eq_right hvw, max_self]
  constructor
  · rintro ⟨⟨h, h1, h2, h3, h4⟩, -, -, -, h3', -⟩
    exact ⟨h, h1, h2, h3', h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h, h1, h2, huv.trans h3, h4⟩, h, h1, h2, h3, h4.trans hvw⟩

theorem toSet_cutLeft_reSlab {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (ht : v ≤ ((Q.reSlab j u w).hi j).re) (ht' : ((Q.reSlab j u w).lo j).re ≤ v) :
    ((Q.reSlab j u w).cutLeft j v ht ht').toSet = (Q.reSlab j u v).toSet := by
  ext z
  rw [mem_toSet_cutLeft, mem_toSet_reSlab, mem_toSet_reSlab, max_eq_right huv,
    max_eq_right (huv.trans hvw)]
  constructor
  · rintro ⟨⟨h, h1, -, h3, h4⟩, h5⟩
    exact ⟨h, h1, h5, h3, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h, h1, h2.trans hvw, h3, h4⟩, h2⟩

theorem toSet_cutRight_reSlab {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (ht : v ≤ ((Q.reSlab j u w).hi j).re) (ht' : ((Q.reSlab j u w).lo j).re ≤ v) :
    ((Q.reSlab j u w).cutRight j v ht ht').toSet = (Q.reSlab j v w).toSet := by
  ext z
  rw [mem_toSet_cutRight, mem_toSet_reSlab, mem_toSet_reSlab, max_eq_right hvw,
    max_eq_right (huv.trans hvw)]
  constructor
  · rintro ⟨⟨h, -, h2, h3, h4⟩, h5⟩
    exact ⟨h, h5, h2, h3, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h, huv.trans h1, h2, h3, h4⟩, h1⟩

theorem toSet_cutLow_imSlab {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (ht : v ≤ ((Q.imSlab j u w).hi j).im) (ht' : ((Q.imSlab j u w).lo j).im ≤ v) :
    ((Q.imSlab j u w).cutLow j v ht ht').toSet = (Q.imSlab j u v).toSet := by
  ext z
  rw [mem_toSet_cutLow, mem_toSet_imSlab, mem_toSet_imSlab, max_eq_right huv,
    max_eq_right (huv.trans hvw)]
  constructor
  · rintro ⟨⟨h, h1, h2, h3, -⟩, h5⟩
    exact ⟨h, h1, h2, h3, h5⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h, h1, h2, h3, h4.trans hvw⟩, h4⟩

theorem toSet_cutHigh_imSlab {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (ht : v ≤ ((Q.imSlab j u w).hi j).im) (ht' : ((Q.imSlab j u w).lo j).im ≤ v) :
    ((Q.imSlab j u w).cutHigh j v ht ht').toSet = (Q.imSlab j v w).toSet := by
  ext z
  rw [mem_toSet_cutHigh, mem_toSet_imSlab, mem_toSet_imSlab, max_eq_right hvw,
    max_eq_right (huv.trans hvw)]
  constructor
  · rintro ⟨⟨h, h1, h2, -, h4⟩, h5⟩
    exact ⟨h, h1, h2, h5, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨⟨h, h1, h2, huv.trans h3, h4⟩, h3⟩

theorem reSlab_subset_thick {u v t δ : ℝ} (hδ : 0 < δ) (huv : u ≤ v) (h1 : t - δ < u)
    (h2 : v < t + δ) : (Q.reSlab j u v).toSet ⊆ (Q.reSlab j t t).thick δ := by
  intro z hz k
  obtain ⟨h, hr1, hr2, hi1, hi2⟩ := mem_toSet_reSlab.1 hz
  rw [max_eq_right huv] at hr2
  by_cases hk : k = j
  · subst hk
    simp only [reSlab, Function.update_self, max_self]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [reSlab, Function.update_of_ne hk]
    obtain ⟨g1, g2, g3, g4⟩ := h k hk
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem imSlab_subset_thick {u v t δ : ℝ} (hδ : 0 < δ) (huv : u ≤ v) (h1 : t - δ < u)
    (h2 : v < t + δ) : (Q.imSlab j u v).toSet ⊆ (Q.imSlab j t t).thick δ := by
  intro z hz k
  obtain ⟨h, hr1, hr2, hi1, hi2⟩ := mem_toSet_imSlab.1 hz
  rw [max_eq_right huv] at hi2
  by_cases hk : k = j
  · subst hk
    simp only [imSlab, Function.update_self, max_self]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [imSlab, Function.update_of_ne hk]
    obtain ⟨g1, g2, g3, g4⟩ := h k hk
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Dimension -/

variable [Fintype σ]

variable (Q) in
/-- The number of non-degenerate real directions of the cube: the coordinates whose rectangle has
positive width, plus those whose rectangle has positive height. -/
def dim : ℕ :=
  (Finset.univ.filter fun k => (Q.lo k).re < (Q.hi k).re).card +
    (Finset.univ.filter fun k => (Q.lo k).im < (Q.hi k).im).card

theorem dim_reSlab_lt (h : (Q.lo j).re < (Q.hi j).re) (t : ℝ) : (Q.reSlab j t t).dim < Q.dim := by
  have h1 : (Finset.univ.filter fun k => ((Q.reSlab j t t).lo k).re <
      ((Q.reSlab j t t).hi k).re) =
      (Finset.univ.filter fun k => (Q.lo k).re < (Q.hi k).re).erase j := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [reSlab]
    · simp [reSlab, hk]
  have h2 : (Finset.univ.filter fun k => ((Q.reSlab j t t).lo k).im <
      ((Q.reSlab j t t).hi k).im) =
      (Finset.univ.filter fun k => (Q.lo k).im < (Q.hi k).im) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [reSlab]
    · simp [reSlab, Function.update_of_ne hk]
  have hj : j ∈ Finset.univ.filter fun k => (Q.lo k).re < (Q.hi k).re := by simpa using h
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  unfold dim
  rw [h1, h2, Finset.card_erase_of_mem hj]
  omega

theorem dim_imSlab_lt (h : (Q.lo j).im < (Q.hi j).im) (t : ℝ) : (Q.imSlab j t t).dim < Q.dim := by
  have h1 : (Finset.univ.filter fun k => ((Q.imSlab j t t).lo k).re <
      ((Q.imSlab j t t).hi k).re) =
      (Finset.univ.filter fun k => (Q.lo k).re < (Q.hi k).re) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [imSlab]
    · simp [imSlab, Function.update_of_ne hk]
  have h2 : (Finset.univ.filter fun k => ((Q.imSlab j t t).lo k).im <
      ((Q.imSlab j t t).hi k).im) =
      (Finset.univ.filter fun k => (Q.lo k).im < (Q.hi k).im).erase j := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [imSlab]
    · simp [imSlab, hk]
  have hj : j ∈ Finset.univ.filter fun k => (Q.lo k).im < (Q.hi k).im := by simpa using h
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  unfold dim
  rw [h1, h2, Finset.card_erase_of_mem hj]
  omega

omit [DecidableEq σ] in
variable (Q) in
/-- A cube of dimension zero is a point. -/
theorem toSet_eq_singleton (h : Q.dim = 0) : Q.toSet = {Q.lo} := by
  unfold dim at h
  have hre : ∀ k, (Q.lo k).re = (Q.hi k).re := fun k => by
    refine le_antisymm (Q.re_le k) (not_lt.1 fun hk => ?_)
    have : k ∈ Finset.univ.filter fun k => (Q.lo k).re < (Q.hi k).re := by simpa using hk
    have := Finset.card_pos.2 ⟨k, this⟩
    omega
  have him : ∀ k, (Q.lo k).im = (Q.hi k).im := fun k => by
    refine le_antisymm (Q.im_le k) (not_lt.1 fun hk => ?_)
    have : k ∈ Finset.univ.filter fun k => (Q.lo k).im < (Q.hi k).im := by simpa using hk
    have := Finset.card_pos.2 ⟨k, this⟩
    omega
  refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 Q.lo_mem)
  funext k
  obtain ⟨h1, h2, h3, h4⟩ := hz k
  rw [← hre k] at h2
  rw [← him k] at h4
  exact Complex.ext (le_antisymm h2 h1) (le_antisymm h4 h3)

omit [DecidableEq σ] in
variable (Q) in
/-- A cube of positive dimension has a non-degenerate real direction. -/
theorem exists_wide (h : Q.dim ≠ 0) :
    (∃ j, (Q.lo j).re < (Q.hi j).re) ∨ ∃ j, (Q.lo j).im < (Q.hi j).im := by
  unfold dim at h
  by_contra hc
  simp only [not_or, not_exists, not_lt] at hc
  obtain ⟨h1, h2⟩ := hc
  have e1 : (Finset.univ.filter fun k => (Q.lo k).re < (Q.hi k).re) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun k _ => not_lt.2 (h1 k)
  have e2 : (Finset.univ.filter fun k => (Q.lo k).im < (Q.hi k).im) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun k _ => not_lt.2 (h2 k)
  rw [e1, e2] at h
  simp at h

/-! ### The slab families of a cube -/

variable (Q j) in
/-- The slabs of `Q` in the direction `re z_j`. -/
def reSlabFamily : SlabFamily (σ → ℂ) (Q.lo j).re (Q.hi j).re where
  K u v := (Q.reSlab j u v).toSet
  union _ _ _ _ huv hvw _ := reSlab_union huv hvw
  inter _ _ _ _ huv hvw _ := reSlab_inter huv hvw
  cousin u v w _ huv hvw _ := by
    have ht : v ≤ ((Q.reSlab j u w).hi j).re := by
      simp only [reSlab, Function.update_self]; exact le_max_of_le_right hvw
    have ht' : ((Q.reSlab j u w).lo j).re ≤ v := by
      simp only [reSlab, Function.update_self]; exact huv
    have := cousinPair_cut (Q.reSlab j u w) j ht ht'
    rwa [toSet_cutLeft_reSlab huv hvw, toSet_cutRight_reSlab huv hvw] at this
  split u v w _ huv hvw _ := by
    have ht : v ≤ ((Q.reSlab j u w).hi j).re := by
      simp only [reSlab, Function.update_self]; exact le_max_of_le_right hvw
    have ht' : ((Q.reSlab j u w).lo j).re ≤ v := by
      simp only [reSlab, Function.update_self]; exact huv
    have := splitPair_cut (Q.reSlab j u w) j ht ht'
    rwa [toSet_cutLeft_reSlab huv hvw, toSet_cutRight_reSlab huv hvw] at this
  tube t _ _ U hU hKU := by
    obtain ⟨δ, hδ, hδU⟩ := (Q.reSlab j t t).exists_thick_subset hU hKU
    exact ⟨δ, hδ, fun u v _ huv _ h1 h2 => (reSlab_subset_thick hδ huv h1 h2).trans hδU⟩

variable (Q j) in
/-- The slabs of `Q` in the direction `im z_j`. -/
def imSlabFamily : SlabFamily (σ → ℂ) (Q.lo j).im (Q.hi j).im where
  K u v := (Q.imSlab j u v).toSet
  union _ _ _ _ huv hvw _ := imSlab_union huv hvw
  inter _ _ _ _ huv hvw _ := imSlab_inter huv hvw
  cousin u v w _ huv hvw _ := by
    have ht : v ≤ ((Q.imSlab j u w).hi j).im := by
      simp only [imSlab, Function.update_self]; exact le_max_of_le_right hvw
    have ht' : ((Q.imSlab j u w).lo j).im ≤ v := by
      simp only [imSlab, Function.update_self]; exact huv
    have := cousinPair_cutIm (Q.imSlab j u w) j ht ht'
    rwa [toSet_cutLow_imSlab huv hvw, toSet_cutHigh_imSlab huv hvw] at this
  split u v w _ huv hvw _ := by
    have ht : v ≤ ((Q.imSlab j u w).hi j).im := by
      simp only [imSlab, Function.update_self]; exact le_max_of_le_right hvw
    have ht' : ((Q.imSlab j u w).lo j).im ≤ v := by
      simp only [imSlab, Function.update_self]; exact huv
    have := splitPair_cutIm (Q.imSlab j u w) j ht ht'
    rwa [toSet_cutLow_imSlab huv hvw, toSet_cutHigh_imSlab huv hvw] at this
  tube t _ _ U hU hKU := by
    obtain ⟨δ, hδ, hδU⟩ := (Q.imSlab j t t).exists_thick_subset hU hKU
    exact ⟨δ, hδ, fun u v _ huv _ h1 h2 => (imSlab_subset_thick hδ huv h1 h2).trans hδU⟩

end Cube

/-! ### Theorems A' and B near cubes -/

section Point

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X} {F : CSheaf 𝒪}

/-- Theorem A' at a point of the domain of a locally finitely generated sheaf. -/
lemma hasGens_singleton {Y : Opens X} (hF : LocFinGen F Y) {p : X} (hp : p ∈ Y) :
    HasGens F {p} := by
  obtain ⟨U, -, hpU, m, ν, hν⟩ := hF p hp
  exact ⟨U, singleton_subset_iff.2 hpU, m, ν, hν⟩

/-- Theorem B at a point. -/
lemma hasSyz_singleton (p : X) : HasSyz F {p} := by
  intro U hU m ν hν s
  obtain ⟨W, hW, hpW, a, ha⟩ := hν U le_rfl s p (hU rfl)
  exact ⟨W, hW, singleton_subset_iff.2 hpW, a, ha⟩

end Point

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **Cartan's Theorems A' and B near closed cubes.** For a coherent sheaf `F` over an open set
`Y ⊆ σ → ℂ` (with respect to the sheaf of holomorphic functions, assuming Oka's coherence of the
structure sheaf) and a closed cube `Q ⊆ Y` of dimension at most `n`, finitely many sections near
`Q` generate `F` near `Q`, and every section near `Q` is a combination of any given generators
near `Q`. -/
theorem cube_engine (hO : OkaProperty (stdHol (σ → ℂ))) (n : ℕ) :
    ∀ (Y : Opens (σ → ℂ)) (F : CSheaf (stdHol (σ → ℂ))), Coherent F Y → ∀ Q : Cube σ,
      Q.dim ≤ n → Q.toSet ⊆ Y → HasGens F Q.toSet ∧ HasSyz F Q.toSet := by
  induction n with
  | zero =>
    intro Y F hF Q hQ hQY
    rw [Q.toSet_eq_singleton (Nat.le_zero.1 hQ)] at hQY ⊢
    exact ⟨hasGens_singleton hF.1 (hQY rfl), hasSyz_singleton _⟩
  | succ n ih =>
    intro Y F hF Q hQ hQY
    by_cases hQn : Q.dim ≤ n
    · exact ih Y F hF Q hQn hQY
    rcases Q.exists_wide (by omega) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hK : (Q.reSlabFamily j).K (Q.lo j).re (Q.hi j).re = Q.toSet :=
        Cube.toSet_reSlab_lo_hi
      have := (Q.reSlabFamily j).engine hO (Q.re_le j)
        (fun Y' G hG hY' t ht ht' => ih Y' G hG (Q.reSlab j t t)
          (by have := Cube.dim_reSlab_lt hj t; omega)
          (((Q.reSlabFamily j).subset ht le_rfl ht').trans hY'))
        hF (hK.symm ▸ hQY)
      rwa [hK] at this
    · have hK : (Q.imSlabFamily j).K (Q.lo j).im (Q.hi j).im = Q.toSet :=
        Cube.toSet_imSlab_lo_hi
      have := (Q.imSlabFamily j).engine hO (Q.im_le j)
        (fun Y' G hG hY' t ht ht' => ih Y' G hG (Q.imSlab j t t)
          (by have := Cube.dim_imSlab_lt hj t; omega)
          (((Q.imSlabFamily j).subset ht le_rfl ht').trans hY'))
        hF (hK.symm ▸ hQY)
      rwa [hK] at this

end Langlands.Analysis.SeveralComplex.CartanCube
