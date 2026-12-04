import Langlands.Sheaf.Equivariant.SmoothFormComplex
import Langlands.Sheaf.CompactSoft

/-! # Softness of the sheaves of descended smooth forms -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Set
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Sheaf.Equivariant.SmoothFormSoftness

open LocalSectionDescent SmoothFormDescent SmoothFormComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
  {T : Type} [TopologicalSpace T]

/-- A real function on `s × T` that near every point is a `C^∞` function of the first
coordinate alone, on a product neighbourhood. -/
def IsSmoothFun (χ : s × T → ℝ) : Prop :=
  ∀ x : s × T, ∃ (V : Set E) (W : Set T) (α : E → ℝ), IsOpen V ∧ IsOpen W ∧ x.1.1 ∈ V ∧
    x.2 ∈ W ∧ ContDiffOn ℝ ∞ α V ∧ ∀ y : s × T, y.1.1 ∈ V → y.2 ∈ W → χ y = α y.1.1

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Alt" q => E [⋀^Fin q]→L[ℝ] F

/-- The product of a smooth form with a smooth function is smooth. -/
theorem IsSmooth.smul {q : ℕ} {O : Opens (Space s T)} {χ : s × T → ℝ} (hχ : IsSmoothFun χ)
    {f : O → Alt q} (hf : IsSmooth O f) : IsSmooth O (fun x => χ x.1 • f x) := fun x => by
  obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
  obtain ⟨V', W', β, hV', hW', hxV', hxW', hβ, hχe⟩ := hχ x.1
  refine ⟨V ∩ V', W ∩ W', fun z => β z • α z,
    hb.anti (hb.1.inter hV') (hb.2.1.inter hW') inter_subset_left inter_subset_left,
    ⟨hxV, hxV'⟩, ⟨hxW, hxW'⟩, (hβ.mono inter_subset_right).smul (hα.mono inter_subset_left),
    fun t ht z hz => ?_⟩
  obtain ⟨hzs, hzO⟩ := hb.mem hz.1 ht.1
  rw [slice_of_mem O _ hzs hzO]
  show χ _ • f ⟨_, hzO⟩ = β z • α z
  rw [← he t ht.1 hz.1, slice_of_mem O f hzs hzO]
  exact congrArg (· • f ⟨_, hzO⟩) (hχe (⟨z, hzs⟩, t) hz.2 ht.2)

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

variable (hs : IsOpen s) {Y : TopCat.{0}} (p : Space s T ⟶ Y) {L : Type} (inv : L → E → E)
  (coeff : L → F →L[ℂ] F) (RT : L → T → T → Prop)
  (hr : ∀ (k : L) (x y : Space s T), labelRel inv RT k x y → p x = p y)

/-- Invariant smooth cutoffs on the cover: for a compact set `K` in an open set `U` of `Y`,
a smooth function `χ` on `s × T`, constant along labelled pairs, which is `1` on the inverse
image of a neighbourhood `W` of `K` and `0` off the inverse image of a compact set `C ⊆ U`. -/
def HasInvariantCutoffs : Prop :=
  ∀ (K : Set Y) (U : Opens Y), IsCompact K → K ⊆ U →
    ∃ (χ : s × T → ℝ) (W : Opens Y) (C : Set Y), K ⊆ W ∧ IsCompact C ∧ C ⊆ U ∧
      IsSmoothFun χ ∧ (∀ (k : L) (x y : Space s T), labelRel inv RT k x y → χ y = χ x) ∧
      (∀ x : Space s T, p x ∈ W → χ x = 1) ∧ (∀ x : Space s T, p x ∉ C → χ x = 0)

/-- With invariant cutoffs on a Hausdorff base, every sheaf of descended smooth forms is
`c`-soft: a section near a compact set, multiplied by a cutoff and extended by zero, is a global
section with compact support and the same germ. -/
theorem isCSoft_formSheaf [T2Space Y] (hcut : HasInvariantCutoffs p inv RT) (q : ℕ) :
    CompactSoft.IsCSoft (formSheaf hs p inv coeff RT hr q) := by
  classical
  rw [CompactSoft.isCSoft_iff]
  intro K hK t
  obtain ⟨U, hKU, f, rfl⟩ := CompactSoft.exists_setGerm_eq _ t
  obtain ⟨χ, W, C, hKW, hC, hCU, hχ, hχi, hχ1, hχ0⟩ := hcut K U hK hKU
  have hf : IsSmooth _ f.1 := f.2.1
  let Cc : Opens Y := ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  let g : (Opens.map p).obj ⊤ → Alt q := fun x =>
    if h : p x.1 ∈ U then χ x.1 • f.1 ⟨x.1, h⟩ else 0
  have hgU (x : (Opens.map p).obj ⊤) (h : p x.1 ∈ U) : g x = χ x.1 • f.1 ⟨x.1, h⟩ :=
    dite_eq_left h
  have hgN (x : (Opens.map p).obj ⊤) (h : p x.1 ∉ U) : g x = 0 := dite_eq_right h
  have hgC (x : (Opens.map p).obj ⊤) (h : p x.1 ∉ C) : g x = 0 := by
    by_cases hU : p x.1 ∈ U
    · rw [hgU x hU, hχ0 x.1 h, zero_smul]
    · exact hgN x hU
  have hgs : IsSmooth ((Opens.map p).obj ⊤) g := fun x => by
    by_cases hx : p x.1 ∈ U
    · obtain ⟨V, W', α, hb, hxV, hxW, hα, he⟩ := IsSmooth.smul hχ hf ⟨x.1, hx⟩
      refine ⟨V, W', α, hb.mono fun _ _ => trivial, hxV, hxW, hα, fun t ht z hz => ?_⟩
      obtain ⟨hzs, hzO⟩ := hb.mem hz ht
      rw [slice_of_mem _ g hzs trivial, hgU ⟨(⟨z, hzs⟩, t), trivial⟩ hzO, ← he t ht hz,
        slice_of_mem ((Opens.map p).obj U) _ hzs hzO]
    · have hxC : x.1 ∈ (Opens.map p).obj Cc := fun h => hx (hCU h)
      obtain ⟨V, W', hb, hxV, hxW⟩ := exists_box hs _ x.1 hxC
      refine ⟨V, W', 0, hb.mono fun _ _ => trivial, hxV, hxW, contDiffOn_const,
        fun t ht z hz => ?_⟩
      obtain ⟨hzs, hzO⟩ := hb.mem hz ht
      rw [slice_of_mem _ g hzs trivial, hgC ⟨(⟨z, hzs⟩, t), trivial⟩ hzO]
      rfl
  have hge : ∀ (k : L) (x y : (Opens.map p).obj ⊤), labelRel inv RT k x.1 y.1 →
      g y = transform inv coeff q k y.1 (g x) := fun k x y h => by
    have hp := hr k x.1 y.1 h
    by_cases hx : p x.1 ∈ U
    · have hy : p y.1 ∈ U := hp ▸ hx
      rw [hgU y hy, hgU x hx, hχi k x.1 y.1 h, LinearMap.map_smul_of_tower,
        f.2.2 k ⟨x.1, hx⟩ ⟨y.1, hy⟩ h]
    · have hy : p y.1 ∉ U := hp ▸ hx
      rw [hgN y hy, hgN x hx, map_zero]
  let G : (formSheaf hs p inv coeff RT hr q).presheaf.obj (op ⊤) := ⟨g, hgs, hge⟩
  refine ⟨G, ?_, ?_⟩
  · refine hC.of_isClosed_subset (CompactSupport.isClosed_support _ _) fun y hy => ?_
    by_contra hyC
    apply hy
    have hz : (formSheaf hs p inv coeff RT hr q).presheaf.map
        (homOfLE le_top : Cc ⟶ ⊤).op G = 0 := by
      apply Subtype.ext
      funext x
      exact hgC ⟨x.1, trivial⟩ x.2
    change (formSheaf hs p inv coeff RT hr q).presheaf.Γgerm y G = 0
    rw [← (formSheaf hs p inv coeff RT hr q).presheaf.Γgerm_res_apply (U := Cc) y hyC G
      (i := homOfLE le_top), hz, map_zero]
  · refine CompactSoft.setGerm_ext _ _ _ (subset_inter hKW hKU)
      (homOfLE le_top : W ⊓ U ⟶ ⊤) (homOfLE inf_le_right : W ⊓ U ⟶ U) ?_
    apply Subtype.ext
    funext x
    change g ⟨x.1, trivial⟩ = f.1 ⟨x.1, _⟩
    rw [hgU _ (x.2.2), hχ1 x.1 x.2.1, one_smul]

end Langlands.Sheaf.Equivariant.SmoothFormSoftness
