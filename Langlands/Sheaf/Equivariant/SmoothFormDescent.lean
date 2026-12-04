import Langlands.Sheaf.Equivariant.LocalSectionDescent
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Descent of smooth differential forms -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Set Filter
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Sheaf.Equivariant.SmoothFormDescent

open LocalSectionDescent

variable {E : Type} [NormedAddCommGroup E] {s : Set E} {T : Type} [TopologicalSpace T]

variable (s T) in
/-- The product `s × T` of a subset of a real normed space with a topological space. -/
abbrev Space : TopCat.{0} := TopCat.of (s × T)

section Slice

variable {G : Type*} [Zero G]

open Classical in
/-- The slice at `t ∈ T` of a function on an open subset `O ⊆ s × T`, as a function on `E`
extended by zero. -/
def slice (O : Opens (Space s T)) (f : O → G) (t : T) (z : E) : G :=
  if h : ∃ hz : z ∈ s, ((⟨z, hz⟩, t) : s × T) ∈ O then f ⟨(⟨z, h.1⟩, t), h.2⟩ else 0

theorem slice_of_mem (O : Opens (Space s T)) (f : O → G) {z : E} (hz : z ∈ s) {t : T}
    (h : ((⟨z, hz⟩, t) : s × T) ∈ O) : slice O f t z = f ⟨(⟨z, hz⟩, t), h⟩ := by
  rw [slice, dite_eq_left_of_eq_true (eq_true ⟨hz, h⟩)]

theorem slice_apply (O : Opens (Space s T)) (f : O → G) (x : O) :
    slice O f x.1.2 x.1.1.1 = f x :=
  slice_of_mem O f x.1.1.2 x.2

theorem slice_restrict {O O' : Opens (Space s T)} (h : O' ≤ O) (f : O → G) {z : E}
    (hz : z ∈ s) {t : T} (hO' : ((⟨z, hz⟩, t) : s × T) ∈ O') :
    slice O' (fun x : O' => f ⟨x.1, h x.2⟩) t z = slice O f t z := by
  rw [slice_of_mem O' _ hz hO', slice_of_mem O f hz (h hO')]

theorem slice_zero {G : Type*} [Zero G] (O : Opens (Space s T)) (t : T) :
    slice O (0 : O → G) t = 0 := by
  funext z
  unfold slice
  split_ifs <;> rfl

theorem slice_add {G : Type*} [AddZeroClass G] (O : Opens (Space s T)) (f g : O → G)
    (t : T) : slice O (f + g) t = slice O f t + slice O g t := by
  funext z
  by_cases h : ∃ hz : z ∈ s, ((⟨z, hz⟩, t) : s × T) ∈ O
  · simp only [slice, dite_eq_left_of_eq_true (eq_true h), Pi.add_apply]
  · simp only [slice, dite_eq_right_of_eq_false (eq_false h), Pi.add_apply, add_zero]

theorem slice_smul {G : Type*} [Zero G] {R : Type*} [Zero R] [SMulWithZero R G]
    (O : Opens (Space s T)) (c : R) (f : O → G) (t : T) :
    slice O (c • f) t = c • slice O f t := by
  funext z
  by_cases h : ∃ hz : z ∈ s, ((⟨z, hz⟩, t) : s × T) ∈ O
  · simp only [slice, dite_eq_left_of_eq_true (eq_true h), Pi.smul_apply]
  · simp only [slice, dite_eq_right_of_eq_false (eq_false h), Pi.smul_apply, smul_zero]

end Slice

section Box

/-- Open sets `V ⊆ s` and `W ⊆ T` with `V × W ⊆ O`. -/
def IsBox (O : Opens (Space s T)) (V : Set E) (W : Set T) : Prop :=
  IsOpen V ∧ IsOpen W ∧ ∀ z ∈ V, ∃ hz : z ∈ s, ∀ t ∈ W, ((⟨z, hz⟩, t) : s × T) ∈ O

theorem IsBox.inter {O : Opens (Space s T)} {V V' : Set E} {W W' : Set T} (h : IsBox O V W)
    (h' : IsBox O V' W') : IsBox O (V ∩ V') (W ∩ W') :=
  ⟨h.1.inter h'.1, h.2.1.inter h'.2.1, fun z hz => by
    obtain ⟨hzs, hzO⟩ := h.2.2 z hz.1
    exact ⟨hzs, fun t ht => hzO t ht.1⟩⟩

theorem IsBox.mono {O O' : Opens (Space s T)} {V : Set E} {W : Set T} (h : IsBox O' V W)
    (hO : O' ≤ O) : IsBox O V W :=
  ⟨h.1, h.2.1, fun z hz => by
    obtain ⟨hzs, hzO⟩ := h.2.2 z hz
    exact ⟨hzs, fun t ht => hO (hzO t ht)⟩⟩

theorem IsBox.anti {O : Opens (Space s T)} {V V' : Set E} {W W' : Set T} (h : IsBox O V W)
    (hV' : IsOpen V') (hW' : IsOpen W') (hV : V' ⊆ V) (hW : W' ⊆ W) : IsBox O V' W' :=
  ⟨hV', hW', fun z hz => by
    obtain ⟨hzs, hzO⟩ := h.2.2 z (hV hz)
    exact ⟨hzs, fun t ht => hzO t (hW ht)⟩⟩

theorem IsBox.mem {O : Opens (Space s T)} {V : Set E} {W : Set T} (h : IsBox O V W) {z : E}
    (hz : z ∈ V) {t : T} (ht : t ∈ W) : ∃ hzs : z ∈ s, ((⟨z, hzs⟩, t) : s × T) ∈ O := by
  obtain ⟨hzs, hzO⟩ := h.2.2 z hz
  exact ⟨hzs, hzO t ht⟩

/-- Every point of an open subset of `s × T` lies in a box in it, when `s` is open. -/
theorem exists_box (hs : IsOpen s) (O : Opens (Space s T)) (x : s × T) (hx : x ∈ O) :
    ∃ (V : Set E) (W : Set T), IsBox O V W ∧ x.1.1 ∈ V ∧ x.2 ∈ W := by
  obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := isOpen_prod_iff.mp O.isOpen x.1 x.2 hx
  obtain ⟨u', hu', hu'u⟩ := isOpen_induced_iff.mp hu
  refine ⟨u' ∩ s, v, ⟨hu'.inter hs, hv, fun z hz => ⟨hz.2, fun t ht => ?_⟩⟩, ?_, hxv⟩
  · apply huv
    refine ⟨?_, ht⟩
    rw [← hu'u]
    exact hz.1
  · refine ⟨?_, x.1.2⟩
    rw [← hu'u] at hxu
    exact hxu

/-- A locally constant function is constant on a box around each point. -/
theorem exists_box_const (hs : IsOpen s) {G : Type*} [Zero G] {O : Opens (Space s T)}
    {f : O → G} (hf : IsLocallyConstant f) (x : O) :
    ∃ (V : Set E) (W : Set T), IsBox O V W ∧ x.1.1.1 ∈ V ∧ x.1.2 ∈ W ∧
      ∀ t ∈ W, ∀ z ∈ V, slice O f t z = f x := by
  obtain ⟨U, hU, hxU, hc⟩ := hf.exists_open x
  let O'' : Opens (Space s T) := ⟨Subtype.val '' U, O.isOpen.isOpenMap_subtype_val U hU⟩
  obtain ⟨V, W, hb, hxV, hxW⟩ := exists_box hs O'' x.1 ⟨x, hxU, rfl⟩
  refine ⟨V, W, hb.mono ?_, hxV, hxW, fun t ht z hz => ?_⟩
  · rintro _ ⟨u, _, rfl⟩
    exact u.2
  · obtain ⟨hzs, u, hu, hu'⟩ := hb.mem hz ht
    have hzO : ((⟨z, hzs⟩, t) : s × T) ∈ O := hu' ▸ u.2
    rw [slice_of_mem O f hzs hzO]
    have he : (⟨_, hzO⟩ : O) = u := Subtype.ext hu'.symm
    rw [he]
    exact hc u hu

end Box

variable [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Alt" q => E [⋀^Fin q]→L[ℝ] F

section Smooth

/-- A function on an open subset `O ⊆ s × T` with values in alternating maps is smooth if
near each point it is the restriction to a box `V × W` of a function smooth on `V` and
independent of the second coordinate. -/
def IsSmooth {q : ℕ} (O : Opens (Space s T)) (f : O → Alt q) : Prop :=
  ∀ x : O, ∃ (V : Set E) (W : Set T) (α : E → Alt q), IsBox O V W ∧ x.1.1.1 ∈ V ∧
    x.1.2 ∈ W ∧ ContDiffOn ℝ ∞ α V ∧ ∀ t ∈ W, EqOn (slice O f t) α V

/-- A smooth form agrees near each point with a function smooth at the first coordinate. -/
theorem IsSmooth.contDiffAt {q : ℕ} {O : Opens (Space s T)} {f : O → Alt q} (hf : IsSmooth O f)
    (x : O) : ContDiffAt ℝ ∞ (slice O f x.1.2) x.1.1.1 := by
  obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
  exact (hα.contDiffAt (hb.1.mem_nhds hxV)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hb.1.mem_nhds hxV) (he _ hxW))

end Smooth

section Analysis

/-- The exterior derivative commutes with a fixed continuous linear map of coefficients. -/
private theorem extDeriv_clm_comp {q : ℕ} (Λ : F →L[ℝ] F) {α : E → Alt q} {x : E}
    (hα : DifferentiableAt ℝ α x) :
    extDeriv (fun y => Λ.compContinuousAlternatingMap (α y)) x =
      Λ.compContinuousAlternatingMap (extDeriv α x) := by
  have hΛ : DifferentiableAt ℝ (fun y => Λ.compContinuousAlternatingMap (α y)) x :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F (Fin q)) Λ).differentiableAt.comp
      x hα
  ext v
  rw [extDeriv_apply hΛ, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    extDeriv_apply hα, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : DifferentiableAt ℝ (fun y => α y (i.removeNth v)) x :=
    (ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).differentiableAt.comp x hα
  rw [map_zsmul]
  congr 1
  have h := (Λ.hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] F => T (v i)) h

/-- Pulling a smooth form back along a smooth map gives a smooth form. -/
private theorem contDiffOn_pullback {q : ℕ} {g : E → E} {α : E → Alt q} {N V : Set E}
    (hN : IsOpen N) (hg : ContDiffOn ℝ ∞ g N) (hNV : MapsTo g N V) (hα : ContDiffOn ℝ ∞ α V) :
    ContDiffOn ℝ ∞ (fun z => (α (g z)).compContinuousLinearMap (fderiv ℝ g z)) N := by
  have hc : ContDiff ℝ ∞ (fun l : E →L[ℝ] E =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM l :
        (E [⋀^Fin q]→L[ℝ] F) →L[ℝ] (E [⋀^Fin q]→L[ℝ] F))) :=
    contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hc.comp_contDiffOn (hg.fderiv_of_isOpen hN (by simp))).clm_apply (hα.comp hg hNV)

end Analysis

section Derivative

/-- The exterior derivative in the first coordinate of a form on an open subset of `s × T`. -/
def formDeriv {q : ℕ} (O : Opens (Space s T)) (f : O → Alt q) (x : O) : Alt (q + 1) :=
  extDeriv (slice O f x.1.2) x.1.1.1

theorem formDeriv_eq {q : ℕ} {O : Opens (Space s T)} {f : O → Alt q} {V : Set E} {W : Set T}
    {α : E → Alt q} (hb : IsBox O V W) (he : ∀ t ∈ W, EqOn (slice O f t) α V) (x : O)
    (hxV : x.1.1.1 ∈ V) (hxW : x.1.2 ∈ W) : formDeriv O f x = extDeriv α x.1.1.1 :=
  (Filter.eventuallyEq_of_mem (hb.1.mem_nhds hxV) (he _ hxW)).extDeriv_eq

theorem slice_formDeriv {q : ℕ} {O : Opens (Space s T)} {f : O → Alt q} {V : Set E}
    {W : Set T} {α : E → Alt q} (hb : IsBox O V W) (he : ∀ t ∈ W, EqOn (slice O f t) α V)
    {t : T} (ht : t ∈ W) : EqOn (slice O (formDeriv O f) t) (extDeriv α) V := fun z hz => by
  obtain ⟨hzs, hzO⟩ := hb.mem hz ht
  rw [slice_of_mem O _ hzs hzO]
  exact formDeriv_eq hb he ⟨_, hzO⟩ hz ht

theorem IsSmooth.formDeriv {q : ℕ} {O : Opens (Space s T)} {f : O → Alt q} (hf : IsSmooth O f) :
    IsSmooth O (formDeriv O f) := fun x => by
  obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
  refine ⟨V, W, extDeriv α, hb, hxV, hxW, ?_, fun t ht => slice_formDeriv hb he ht⟩
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).contDiff.comp_contDiffOn
    (hα.fderiv_of_isOpen hb.1 (m := ∞) (by simp))).congr fun z _ => rfl

theorem formDeriv_add {q : ℕ} {O : Opens (Space s T)} {f g : O → Alt q} (hf : IsSmooth O f)
    (hg : IsSmooth O g) : formDeriv O (f + g) = formDeriv O f + formDeriv O g := by
  funext x
  rw [Pi.add_apply, formDeriv, slice_add]
  exact extDeriv_add ((hf.contDiffAt x).differentiableAt (by simp))
    ((hg.contDiffAt x).differentiableAt (by simp))

/-- The exterior derivative commutes with restriction to smaller open sets. -/
theorem formDeriv_restrict (hs : IsOpen s) {q : ℕ} {O O' : Opens (Space s T)} (h : O' ≤ O)
    (f : O → Alt q) (x : O') :
    formDeriv O' (fun y : O' => f ⟨y.1, h y.2⟩) x = formDeriv O f ⟨x.1, h x.2⟩ := by
  obtain ⟨V, W, hb, hxV, hxW⟩ := exists_box hs O' x.1 x.2
  apply Filter.EventuallyEq.extDeriv_eq
  refine Filter.eventuallyEq_of_mem (hb.1.mem_nhds hxV) fun z hz => ?_
  obtain ⟨hzs, hzO⟩ := hb.mem hz hxW
  exact slice_restrict h f hzs hzO

/-- The exterior derivative squares to zero. -/
theorem formDeriv_formDeriv {q : ℕ} {O : Opens (Space s T)} {f : O → Alt q}
    (hf : IsSmooth O f) : formDeriv O (formDeriv O f) = 0 := by
  funext x
  obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
  rw [formDeriv_eq hb (fun t ht => slice_formDeriv hb he ht) x hxV hxW, Pi.zero_apply]
  exact extDeriv_extDeriv_apply (hα.contDiffAt (hb.1.mem_nhds hxV)) (by simp)

end Derivative

section Pullback

variable {T' : Type} [TopologicalSpace T']

/-- Smooth forms pull back to smooth forms along `id × θ`. -/
theorem IsSmooth.comp_prodMap (hs : IsOpen s) {q : ℕ} {θ : T' → T} (hθ : Continuous θ)
    {O : Opens (Space s T)} {O' : Opens (Space s T')}
    (h : ∀ x ∈ O', ((x.1, θ x.2) : s × T) ∈ O) {f : O → Alt q} (hf : IsSmooth O f) :
    IsSmooth O' (fun x : O' => f ⟨(x.1.1, θ x.1.2), h x.1 x.2⟩) := fun x => by
  obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf ⟨(x.1.1, θ x.1.2), h x.1 x.2⟩
  obtain ⟨V', W', hb', hxV', hxW'⟩ := exists_box hs O' x.1 x.2
  refine ⟨V ∩ V', W' ∩ θ ⁻¹' W, α, hb'.anti (hb.1.inter hb'.1)
    (hb'.2.1.inter (hb.2.1.preimage hθ)) inter_subset_right inter_subset_left, ⟨hxV, hxV'⟩,
    ⟨hxW', hxW⟩, hα.mono inter_subset_left, fun t ht z hz => ?_⟩
  obtain ⟨hzs, hzO'⟩ := hb'.mem hz.2 ht.1
  rw [slice_of_mem O' _ hzs hzO', ← he (θ t) ht.2 hz.1, slice_of_mem O f hzs (h _ hzO')]

/-- The exterior derivative commutes with pullback along `id × θ`. -/
theorem formDeriv_comp_prodMap (hs : IsOpen s) {q : ℕ} {θ : T' → T}
    {O : Opens (Space s T)} {O' : Opens (Space s T')}
    (h : ∀ x ∈ O', ((x.1, θ x.2) : s × T) ∈ O) (f : O → Alt q) (x : O') :
    formDeriv O' (fun x : O' => f ⟨(x.1.1, θ x.1.2), h x.1 x.2⟩) x =
      formDeriv O f ⟨(x.1.1, θ x.1.2), h x.1 x.2⟩ := by
  obtain ⟨V', W', hb', hxV', hxW'⟩ := exists_box hs O' x.1 x.2
  apply Filter.EventuallyEq.extDeriv_eq
  refine Filter.eventuallyEq_of_mem (hb'.1.mem_nhds hxV') fun z hz => ?_
  obtain ⟨hzs, hzO'⟩ := hb'.mem hz hxW'
  rw [slice_of_mem O' _ hzs hzO', slice_of_mem O f hzs (h _ hzO')]

end Pullback

section Constants

/-- The constant `0`-form with value `v`. -/
abbrev constForm (v : F) : Alt 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v

theorem isSmooth_constForm (hs : IsOpen s) {O : Opens (Space s T)} {f : O → F}
    (hf : IsLocallyConstant f) : IsSmooth O (fun x => constForm (E := E) (f x)) := fun x => by
  obtain ⟨V, W, hb, hxV, hxW, hc⟩ :=
    exists_box_const hs (hf.comp (constForm (E := E) (F := F))) x
  exact ⟨V, W, fun _ => constForm (f x), hb, hxV, hxW, contDiffOn_const,
    fun t ht z hz => hc t ht z hz⟩

/-- The exterior derivative of a locally constant `0`-form vanishes. -/
theorem formDeriv_constForm (hs : IsOpen s) {O : Opens (Space s T)} {f : O → F}
    (hf : IsLocallyConstant f) : formDeriv O (fun x => constForm (E := E) (f x)) = 0 := by
  funext x
  obtain ⟨V, W, hb, hxV, hxW, hc⟩ :=
    exists_box_const hs (f := fun x => constForm (E := E) (f x))
      (hf.comp (constForm (E := E) (F := F))) x
  rw [formDeriv_eq hb (α := fun _ => constForm (f x)) (fun t ht z hz => hc t ht z hz) x hxV hxW,
    Pi.zero_apply]
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F
    (fderiv ℝ (fun _ => constForm (E := E) (f x)) x.1.1.1) = 0
  rw [fderiv_const_apply, map_zero]

end Constants

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

section Complex

variable (s T) in
/-- The smooth `q`-forms on the open subsets of `s × T`: smooth in the first coordinate and
locally constant in the second. -/
def forms (hs : IsOpen s) (q : ℕ) : LocalSubmodules (Space s T) ℂ (Alt q) where
  carrier O :=
    { carrier := {f | IsSmooth O f}
      zero_mem' := fun x => by
        obtain ⟨V, W, hb, hxV, hxW⟩ := exists_box hs O x.1 x.2
        refine ⟨V, W, 0, hb, hxV, hxW, contDiffOn_const, fun t _ z _ => ?_⟩
        rw [slice_zero]
      add_mem' := fun {f g} hf hg x => by
        obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
        obtain ⟨V', W', α', hb', hxV', hxW', hα', he'⟩ := hg x
        refine ⟨V ∩ V', W ∩ W', α + α', hb.inter hb', ⟨hxV, hxV'⟩, ⟨hxW, hxW'⟩,
          (hα.mono inter_subset_left).add (hα'.mono inter_subset_right),
          fun t ht z hz => ?_⟩
        rw [slice_add, Pi.add_apply, he t ht.1 hz.1, he' t ht.2 hz.2]
        rfl
      smul_mem' := fun c f hf x => by
        obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
        refine ⟨V, W, c • α, hb, hxV, hxW, hα.const_smul c, fun t ht z hz => ?_⟩
        rw [slice_smul, Pi.smul_apply, he t ht hz]
        rfl }
  restrict {O O'} h {f} hf := fun x => by
    obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf ⟨x.1, h x.2⟩
    obtain ⟨V', W', hb', hxV', hxW'⟩ := exists_box hs O' x.1 x.2
    refine ⟨V ∩ V', W ∩ W', α, hb'.anti (hb.1.inter hb'.1) (hb.2.1.inter hb'.2.1)
      inter_subset_right inter_subset_right, ⟨hxV, hxV'⟩,
      ⟨hxW, hxW'⟩, hα.mono inter_subset_left, fun t ht z hz => ?_⟩
    obtain ⟨hzs, hzO⟩ := hb'.mem hz.2 ht.2
    rw [slice_restrict h f hzs hzO]
    exact he t ht.1 hz.1
  isLocal {O} f hf := fun x => by
    obtain ⟨O', h, hxO', hf'⟩ := hf x
    obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf' ⟨x.1, hxO'⟩
    refine ⟨V, W, α, hb.mono h, hxV, hxW, hα, fun t ht z hz => ?_⟩
    obtain ⟨hzs, hzO⟩ := hb.mem hz ht
    rw [← slice_restrict h f hzs hzO]
    exact he t ht hz

theorem mem_forms (hs : IsOpen s) {q : ℕ} (O : Opens (Space s T)) (f : O → Alt q) :
    f ∈ (forms (F := F) s T hs q).carrier O ↔ IsSmooth O f :=
  Iff.rfl

/-- The exterior derivative is complex linear for forms with complex coefficients. -/
private theorem extDeriv_complex_smul {q : ℕ} (c : ℂ) {α : E → Alt q} {x : E}
    (hα : DifferentiableAt ℝ α x) : extDeriv (c • α) x = c • extDeriv α x := by
  have h := extDeriv_clm_comp (c • ContinuousLinearMap.id ℝ F) hα
  have he : (fun y => (c • ContinuousLinearMap.id ℝ F).compContinuousAlternatingMap (α y)) =
      c • α := by
    funext y
    ext v
    rfl
  rw [he] at h
  rw [h]
  ext v
  rfl

theorem formDeriv_smul {q : ℕ} (c : ℂ) {O : Opens (Space s T)} {f : O → Alt q}
    (hf : IsSmooth O f) : formDeriv O (c • f) = c • formDeriv O f := by
  funext x
  rw [Pi.smul_apply, formDeriv, slice_smul]
  exact extDeriv_complex_smul c ((hf.contDiffAt x).differentiableAt (by simp))

/-- The exterior derivative as a complex linear map from smooth `q`-forms to smooth
`(q + 1)`-forms on an open set. -/
def derivHom (hs : IsOpen s) (q : ℕ) (O : Opens (Space s T)) :
    (forms (F := F) s T hs q).carrier O →ₗ[ℂ] (forms (F := F) s T hs (q + 1)).carrier O where
  toFun f := ⟨formDeriv O f.1, IsSmooth.formDeriv f.2⟩
  map_add' f g := Subtype.ext (formDeriv_add f.2 g.2)
  map_smul' c f := Subtype.ext (formDeriv_smul c f.2)

theorem derivHom_apply (hs : IsOpen s) (q : ℕ) (O : Opens (Space s T))
    (f : (forms (F := F) s T hs q).carrier O) : (derivHom hs q O f).1 = formDeriv O f.1 :=
  rfl

end Complex

section Equivariance

variable {L : Type} (inv : L → E → E) (coeff : L → F →L[ℂ] F) (RT : L → T → T → Prop)

/-- Labelled pairs of points: `labelRel k (inv k z, t) (z, t')` whenever `RT k t t'`. -/
def labelRel (k : L) (x y : Space s T) : Prop :=
  x.1.1 = inv k y.1.1 ∧ RT k x.2 y.2

/-- The transformation of `q`-forms attached to a label at the point `y`:
`η ↦ coeff k ∘ η ∘ D(inv k)(y)`. -/
def transform (q : ℕ) (k : L) (y : Space s T) : (Alt q) →ₗ[ℂ] (Alt q) where
  toFun η := ((coeff k).restrictScalars ℝ).compContinuousAlternatingMap
    (η.compContinuousLinearMap (fderiv ℝ (inv k) y.1.1))
  map_add' η η' := by
    ext v
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, map_add]
  map_smul' c η := by
    ext v
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.coe_restrictScalars', map_smul,
      RingHom.id_apply]

theorem transform_apply (q : ℕ) (k : L) (y : Space s T) (η : Alt q) (v : Fin q → E) :
    transform inv coeff q k y η v = coeff k (η fun i => fderiv ℝ (inv k) y.1.1 (v i)) :=
  rfl

/-- The exterior derivative preserves the transformation laws of smooth forms. -/
theorem formDeriv_transform (hs : IsOpen s) (hinv : ∀ k, ContDiffOn ℝ ∞ (inv k) s) {q : ℕ}
    {O : Opens (Space s T)} {f : O → Alt q} (hf : IsSmooth O f)
    (hfe : ∀ (k : L) (x y : O), labelRel inv RT k x.1 y.1 →
      f y = transform inv coeff q k y.1 (f x))
    (k : L) (x y : O) (hxy : labelRel inv RT k x.1 y.1) :
    formDeriv O f y = transform inv coeff (q + 1) k y.1 (formDeriv O f x) := by
  obtain ⟨V₁, W₁, hb₁, hyV, hyW⟩ := exists_box hs O y.1 y.2
  obtain ⟨V₂, W₂, α, hb₂, hxV, hxW, hα, he⟩ := hf x
  have hxz : x.1.1.1 = inv k y.1.1.1 := hxy.1
  have hN : IsOpen (s ∩ inv k ⁻¹' V₂) :=
    (hinv k).continuousOn.isOpen_inter_preimage hs hb₂.1
  have hyN : y.1.1.1 ∈ s ∩ inv k ⁻¹' V₂ := ⟨y.1.1.2, by
    rw [mem_preimage, ← hxz]
    exact hxV⟩
  have hloc : slice O f y.1.2 =ᶠ[𝓝 y.1.1.1] fun z =>
      ((coeff k).restrictScalars ℝ).compContinuousAlternatingMap
        ((α (inv k z)).compContinuousLinearMap (fderiv ℝ (inv k) z)) := by
    filter_upwards [hb₁.1.mem_nhds hyV, hN.mem_nhds hyN] with z hz₁ hz₂
    obtain ⟨hzs, hzO⟩ := hb₁.mem hz₁ hyW
    obtain ⟨hws, hwO⟩ := hb₂.mem hz₂.2 hxW
    rw [slice_of_mem O f hzs hzO, hfe k ⟨_, hwO⟩ ⟨_, hzO⟩ ⟨rfl, hxy.2⟩,
      ← he x.1.2 hxW hz₂.2, slice_of_mem O f hws hwO]
    rfl
  have hαd : DifferentiableAt ℝ α (inv k y.1.1.1) :=
    (hα.contDiffAt (hb₂.1.mem_nhds (hxz ▸ hxV))).differentiableAt (by simp)
  have hinvd : ContDiffAt ℝ ∞ (inv k) y.1.1.1 := (hinv k).contDiffAt (hs.mem_nhds y.1.1.2)
  have hpd : DifferentiableAt ℝ
      (fun z => (α (inv k z)).compContinuousLinearMap (fderiv ℝ (inv k) z)) y.1.1.1 :=
    ((contDiffOn_pullback hN ((hinv k).mono inter_subset_left) (fun z hz => hz.2) hα).contDiffAt
      (hN.mem_nhds hyN)).differentiableAt (by simp)
  have hd : formDeriv O f x = extDeriv α (inv k y.1.1.1) := by
    rw [formDeriv_eq hb₂ he x hxV hxW, hxz]
  rw [hd]
  change extDeriv (slice O f y.1.2) y.1.1.1 = _
  rw [hloc.extDeriv_eq, extDeriv_clm_comp _ hpd, extDeriv_pullback hαd hinvd (by simp)]
  rfl

end Equivariance

section Augmentation

variable (s T) in
/-- The locally constant functions on the open subsets of `s × T`. -/
def locallyConstant : LocalSubmodules (Space s T) ℂ F where
  carrier O :=
    { carrier := {f | IsLocallyConstant f}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun hf hg => hf.add hg
      smul_mem' := fun c _ hf => hf.comp (c • ·) }
  restrict h f hf := hf.comp_continuous (continuous_subtype_val.subtype_mk _)
  isLocal {O} f hf := by
    apply (IsLocallyConstant.iff_exists_open f).2
    intro x
    obtain ⟨O', h, hxO', hf'⟩ := hf x
    let incl : O' → O := fun z => ⟨z.1, h z.2⟩
    have hoi : IsOpenMap incl := O'.isOpen.isOpenMap_subtype_val.subtype_mk _
    obtain ⟨U, hU, hxU, hc⟩ := (show IsLocallyConstant _ from hf').exists_open ⟨x.1, hxO'⟩
    refine ⟨incl '' U, hoi _ hU, ⟨⟨x.1, hxO'⟩, hxU, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hc z hz

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem mem_locallyConstant (O : Opens (Space s T)) (f : O → F) :
    f ∈ (locallyConstant (F := F) s T).carrier O ↔ IsLocallyConstant f :=
  Iff.rfl

/-- The augmentation from locally constant functions to smooth `0`-forms. -/
def augment (hs : IsOpen s) (O : Opens (Space s T)) :
    (locallyConstant (F := F) s T).carrier O →ₗ[ℂ] (forms (F := F) s T hs 0).carrier O where
  toFun f := ⟨fun x => constForm (f.1 x), isSmooth_constForm hs f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem augment_apply (hs : IsOpen s) (O : Opens (Space s T))
    (f : (locallyConstant (F := F) s T).carrier O) (x : O) :
    (augment hs O f).1 x = constForm (f.1 x) :=
  rfl

theorem transform_constForm {L : Type} (inv : L → E → E) (coeff : L → F →L[ℂ] F) (k : L)
    (y : Space s T) (v : F) :
    transform inv coeff 0 k y (constForm v) = constForm (coeff k v) := by
  ext u
  rfl

end Augmentation

end Langlands.Sheaf.Equivariant.SmoothFormDescent
