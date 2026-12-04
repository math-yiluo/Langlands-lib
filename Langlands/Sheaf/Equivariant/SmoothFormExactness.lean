import Langlands.Sheaf.Equivariant.SmoothFormComplex
import Langlands.Sheaf.TopologicalLocalExactness
import Langlands.Analysis.ConvexPoincare

/-! # Exactness of the de Rham complex of descended smooth forms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Set Filter
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Sheaf.Equivariant.SmoothFormExactness

open LocalSectionDescent SmoothFormDescent SmoothFormComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Alt" q => E [⋀^Fin q]→L[ℝ] F

section Analysis

/-- The exterior derivative commutes with translation. -/
private theorem extDeriv_comp_add_right {n : ℕ} {w : E → Alt n} {z b : E}
    (hw : DifferentiableAt ℝ w (z + b)) :
    extDeriv (fun x => w (x + b)) z = extDeriv w (z + b) := by
  have h := extDeriv_pullback (r := ∞) (f := fun x : E => x + b) (x := z) hw
    (contDiff_id.add contDiff_const).contDiffAt (by simp)
  have hd (x : E) : fderiv ℝ (fun x : E => x + b) x = ContinuousLinearMap.id ℝ E := by
    rw [fderiv_add_const, fderiv_fun_id]
  have hc {m : ℕ} (a : Alt m) : a.compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = a := by
    ext v
    rfl
  simp only [hd, hc] at h
  exact h

/-- A smooth closed form of positive degree on an open convex set has a smooth primitive there. -/
theorem exists_primitive [CompleteSpace F] {q : ℕ} {B : Set E} (hB : IsOpen B)
    (hc : Convex ℝ B) {φ : E → Alt (q + 1)} (hφ : ContDiffOn ℝ ∞ φ B)
    (hclosed : EqOn (extDeriv φ) 0 B) :
    ∃ η : E → Alt q, ContDiffOn ℝ ∞ η B ∧ EqOn (extDeriv η) φ B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨0, contDiffOn_empty, eqOn_empty _ _⟩
  have htr : ContDiff ℝ ∞ (fun x : E => x + b) := contDiff_id.add contDiff_const
  have hB' : IsOpen ((fun x : E => x + b) ⁻¹' B) := hB.preimage htr.continuous
  have hdiff (x : E) (hx : x + b ∈ B) : DifferentiableAt ℝ φ (x + b) :=
    (hφ.contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨η, hη, hd⟩ := Langlands.Analysis.exists_primitive_of_convex hB'
    (hc.translate_preimage_left b) (by simpa using hb)
    (φ := fun x => φ (x + b)) (hφ.comp htr.contDiffOn fun x hx => hx)
    (fun x hx => by
      rw [extDeriv_comp_add_right (hdiff x hx)]
      exact hclosed hx)
  have htr' : ContDiff ℝ ∞ (fun x : E => x - b) := contDiff_id.sub contDiff_const
  refine ⟨fun x => η (x - b), hη.comp htr'.contDiffOn fun x hx => by simpa using hx,
    fun x hx => ?_⟩
  have hx' : x - b + b ∈ B := by simpa using hx
  have hηd : DifferentiableAt ℝ η (x + -b) := by
    rw [← sub_eq_add_neg]
    exact (hη.contDiffAt (hB'.mem_nhds hx')).differentiableAt (by simp)
  have h := extDeriv_comp_add_right (z := x) (w := η) hηd
  simp only [← sub_eq_add_neg] at h
  rw [h, hd hx']
  simp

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

variable {s : Set E} {T : Type} [TopologicalSpace T]

section ZeroForms

/-- A smooth `0`-form with vanishing exterior derivative has locally constant values. -/
theorem isLocallyConstant_of_formDeriv_eq_zero {O : Opens (Space s T)}
    {f : O → Alt 0} (hf : IsSmooth O f) (hd : formDeriv O f = 0) :
    IsLocallyConstant fun x => f x 0 := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  obtain ⟨V, W, α, hb, hxV, hxW, hα, he⟩ := hf x
  let a : E → F := fun z => α z 0
  have ha : ContDiffOn ℝ ∞ a V :=
    (ContinuousAlternatingMap.apply ℝ E F (0 : Fin 0 → E)).contDiff.comp_contDiffOn hα
  have hda : EqOn (fderiv ℝ a) 0 V := fun z hz => by
    obtain ⟨hzs, hzO⟩ := hb.mem hz hxW
    have h0 : extDeriv α z = 0 := by
      rw [← formDeriv_eq hb he ⟨_, hzO⟩ hz hxW]
      exact congrFun hd _
    have hαc : α = fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (a z) := by
      funext z'
      ext v
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply, Subsingleton.elim v 0]
    rw [hαc, extDeriv_constOfIsEmpty] at h0
    ext u
    have h1 := congrArg (fun φ => φ (fun _ => u)) h0
    simpa using h1
  have hU := hb.1.isOpen_inter_preimage_of_fderiv_eq_zero (ha.differentiableOn (by simp)) hda
    {a x.1.1.1}
  refine ⟨{x' : O | x'.1.1.1 ∈ V ∩ a ⁻¹' {a x.1.1.1} ∧ x'.1.2 ∈ W},
    (hU.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).inter
      (hb.2.1.preimage (continuous_snd.comp continuous_subtype_val)),
    ⟨⟨hxV, rfl⟩, hxW⟩, fun x' hx' => ?_⟩
  have hval (y : O) (hyV : y.1.1.1 ∈ V) (hyW : y.1.2 ∈ W) : f y 0 = a y.1.1.1 := by
    rw [← slice_apply O f y, he _ hyW hyV]
  rw [hval x' hx'.1.1 hx'.2, hval x hxV hxW]
  exact hx'.1.2

end ZeroForms

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

section Augmentation

variable (hs : IsOpen s) {Y : TopCat.{0}} (p : Space s T ⟶ Y) {L : Type} (inv : L → E → E)
  (coeff : L → F →L[ℂ] F) (RT : L → T → T → Prop)
  (hr : ∀ (k : L) (x y : Space s T), labelRel inv RT k x y → p x = p y)
  (hinv : ∀ k, ContDiffOn ℝ ∞ (inv k) s)

/-- The augmentation of the de Rham complex is a monomorphism. -/
theorem mono_augmentation : Mono (augmentation hs p inv coeff RT hr) := by
  have h (V : (Opens Y)ᵒᵖ) : Mono ((augmentation hs p inv coeff RT hr).hom.app V) := by
    rw [ModuleCat.mono_iff_injective]
    intro f f' hff'
    apply Subtype.ext
    funext x
    have h1 := congrArg (fun g => g.1 x 0) hff'
    exact h1
  have : Mono (augmentation hs p inv coeff RT hr).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map this

/-- The augmented de Rham complex is exact in degree zero: a smooth `0`-form with vanishing
exterior derivative is a section of the sheaf of equivariant locally constant functions. -/
theorem exact_augmentation :
    (ShortComplex.mk (augmentation hs p inv coeff RT hr)
      (formDifferential hs p inv coeff RT hr hinv 0)
      (augmentation_comp hs p inv coeff RT hr hinv)).Exact := by
  refine (TopologicalLocalExactness.exact_iff_locally _).2 fun V c hc x hx => ?_
  have hd : formDeriv _ c.1 = 0 := congrArg Subtype.val hc
  refine ⟨V, le_rfl, hx, ⟨fun y => c.1 y 0, isLocallyConstant_of_formDeriv_eq_zero c.2.1 hd,
    fun k y y' h => ?_⟩, ?_⟩
  · change c.1 y' 0 = coeff k (c.1 y 0)
    rw [c.2.2 k y y' h, transform_apply]
    congr 2
    exact Subsingleton.elim _ _
  · apply Subtype.ext
    funext y
    ext v
    change c.1 y 0 = c.1 y v
    rw [Subsingleton.elim v 0]

/-- The augmentation is a quasi-isomorphism once the de Rham complex is exact in every positive
degree. -/
theorem quasiIso_resolution_of_exact
    (hn : ∀ q, (ShortComplex.mk (formDifferential hs p inv coeff RT hr hinv q)
      (formDifferential hs p inv coeff RT hr hinv (q + 1))
      (formDifferential_comp hs p inv coeff RT hr hinv q)).Exact) :
    QuasiIso (resolution hs p inv coeff RT hr hinv) := by
  have h01 : (formComplex hs p inv coeff RT hr hinv).d 0 1 =
      formDifferential hs p inv coeff RT hr hinv 0 :=
    formComplex_d hs p inv coeff RT hr hinv 0
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
        ⟨exact_augmentation hs p inv coeff RT hr hinv, mono_augmentation hs p inv coeff RT hr⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp _).trans (Eq.trans
          (resolution_f_zero hs p inv coeff RT hr hinv).symm (Category.comp_id _).symm))
        ((Category.id_comp _).trans (Eq.trans h01.symm (Category.comp_id _).symm))
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
      refine (ShortComplex.exact_iff_of_iso ?_).1 (hn n)
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp _).trans (Eq.trans (formComplex_d hs p inv coeff RT hr hinv n)
          (Category.comp_id _).symm))
        ((Category.id_comp _).trans (Eq.trans (formComplex_d hs p inv coeff RT hr hinv (n + 1))
          (Category.comp_id _).symm))
    · exact CochainComplex.exactAt_succ_single_obj _ _

end Augmentation

section Action

variable {Γ : Type} [Group Γ]

/-- A smooth action of a group on an open subset `s` of a real normed space, given by maps of
the ambient space that preserve `s`. -/
structure IsSmoothAction (s : Set E) (act : Γ → E → E) : Prop where
  mapsTo : ∀ γ, MapsTo (act γ) s s
  one : ∀ z ∈ s, act 1 z = z
  mul : ∀ γ γ', ∀ z ∈ s, act (γ * γ') z = act γ (act γ' z)
  smooth : ∀ γ, ContDiffOn ℝ ∞ (act γ) s

variable [MulAction Γ T]

/-- The maps `act γ⁻¹`, the first component of the labelled pairs of an action. -/
abbrev actInv (act : Γ → E → E) : Γ → E → E := fun γ => act γ⁻¹

/-- The relation `t' = γ • t` on the second factor. -/
abbrev actRT (Γ T : Type) [Group Γ] [MulAction Γ T] : Γ → T → T → Prop :=
  fun γ t t' => t' = γ • t

/-- The coefficients of the labelled pairs of an action. -/
abbrev actCoeff (ρ : Γ →* (F →L[ℂ] F)) : Γ → F →L[ℂ] F := fun γ => ρ γ

/-- The labelled pairs `y = γ • x` of the diagonal action on `s × T`. -/
abbrev actRel (act : Γ → E → E) : Γ → Space s T → Space s T → Prop :=
  labelRel (actInv act) (actRT Γ T)

variable {act : Γ → E → E} (hact : IsSmoothAction s act) (ρ : Γ →* (F →L[ℂ] F))

include hact in
theorem actRel_one (x : Space s T) : actRel act 1 x x := by
  refine ⟨?_, ?_⟩
  · change x.1.1 = act 1⁻¹ x.1.1
    rw [inv_one, hact.one _ x.1.2]
  · change x.2 = (1 : Γ) • x.2
    rw [one_smul]

include hact in
theorem actRel_mul {γ γ' : Γ} {x y z : Space s T} (h : actRel act γ x y)
    (h' : actRel act γ' y z) : actRel act (γ' * γ) x z := by
  refine ⟨?_, ?_⟩
  · change x.1.1 = act (γ' * γ)⁻¹ z.1.1
    have h1 : x.1.1 = act γ⁻¹ y.1.1 := h.1
    have h2 : y.1.1 = act γ'⁻¹ z.1.1 := h'.1
    rw [mul_inv_rev, hact.mul _ _ _ z.1.2, ← h2]
    exact h1
  · change z.2 = (γ' * γ) • x.2
    rw [h'.2, h.2, mul_smul]

include hact in
theorem actRel_inv {γ : Γ} {x y : Space s T} (h : actRel act γ x y) : actRel act γ⁻¹ y x := by
  refine ⟨?_, ?_⟩
  · change y.1.1 = act γ⁻¹⁻¹ x.1.1
    rw [inv_inv, h.1, ← hact.mul _ _ _ y.1.2, mul_inv_cancel, hact.one _ y.1.2]
  · change x.2 = γ⁻¹ • y.2
    rw [h.2, inv_smul_smul]

include hact in
theorem act_inv_eq_self {γ : Γ} {B : Set E} (hBs : B ⊆ s) (hγ : ∀ z ∈ B, act γ z = z) :
    ∀ z ∈ B, act γ⁻¹ z = z := fun z hz => by
  conv_lhs => rw [← hγ z hz]
  rw [← hact.mul _ _ _ (hBs hz), inv_mul_cancel, hact.one _ (hBs hz)]

omit [MulAction Γ T] in
include hact in
/-- An element acting trivially on the coefficients and on an open set acts trivially on forms at
the points of that set. -/
theorem transform_eq_self {q : ℕ} {γ : Γ} {B : Set E} (hB : IsOpen B) (hBs : B ⊆ s)
    (hρ : ρ γ = 1) (hγ : ∀ z ∈ B, act γ z = z) {y : Space s T} (hy : y.1.1 ∈ B) (η : Alt q) :
    transform (actInv act) (actCoeff ρ) q γ y η = η := by
  have he : act γ⁻¹ =ᶠ[𝓝 y.1.1] id :=
    Filter.eventuallyEq_of_mem (hB.mem_nhds hy) (act_inv_eq_self hact hBs hγ)
  have hd : fderiv ℝ (act γ⁻¹) y.1.1 = ContinuousLinearMap.id ℝ E := by
    rw [he.fderiv_eq, fderiv_id]
  ext v
  rw [transform_apply]
  simp only [actInv, actCoeff, hd, hρ, one_apply_eq_self,
    ContinuousLinearMap.id_apply]

omit [MulAction Γ T] in
include hact in
theorem transform_one (hs : IsOpen s) {q : ℕ} (y : Space s T) (η : Alt q) :
    transform (actInv act) (actCoeff ρ) q 1 y η = η :=
  transform_eq_self hact ρ hs subset_rfl (map_one ρ) (fun z hz => hact.one z hz) y.1.2 η

include hact in
/-- The transformations of forms compose along labelled pairs. -/
theorem transform_mul (hs : IsOpen s) {q : ℕ} {γ γ₁ : Γ} {x x' : Space s T}
    (h : actRel act γ₁ x x') (η : Alt q) :
    transform (actInv act) (actCoeff ρ) q (γ₁ * γ) x' η =
      transform (actInv act) (actCoeff ρ) q γ₁ x'
        (transform (actInv act) (actCoeff ρ) q γ x η) := by
  have hd : fderiv ℝ (act (γ₁ * γ)⁻¹) x'.1.1 =
      (fderiv ℝ (act γ⁻¹) x.1.1).comp (fderiv ℝ (act γ₁⁻¹) x'.1.1) := by
    have he : act (γ₁ * γ)⁻¹ =ᶠ[𝓝 x'.1.1] act γ⁻¹ ∘ act γ₁⁻¹ :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds x'.1.2) fun z hz => by
        rw [mul_inv_rev, hact.mul _ _ _ hz]
        rfl
    have hx : x.1.1 = act γ₁⁻¹ x'.1.1 := h.1
    rw [he.fderiv_eq, hx]
    refine fderiv_comp x'.1.1 ?_ ?_
    · rw [← hx]
      exact ((hact.smooth _).contDiffAt (hs.mem_nhds x.1.2)).differentiableAt (by simp)
    · exact ((hact.smooth _).contDiffAt (hs.mem_nhds x'.1.2)).differentiableAt (by simp)
  ext v
  simp only [transform_apply, actInv, actCoeff, hd, map_mul, mul_apply_eq_comp,
    ContinuousLinearMap.comp_apply]

/-- The action of `γ` on a point of `s × T`. -/
def smulPt (γ : Γ) (x : Space s T) : Space s T :=
  (⟨act γ x.1.1, hact.mapsTo γ x.1.2⟩, γ • x.2)

variable (act) in
/-- A free slice of an open set `O ⊆ s × T`: an open convex set `B ⊆ s` and an open set
`S ⊆ T` such that `O` is the union of the translates of `B × S`, any element carrying a point of
`B × S` to a point of `B × S` acts trivially on `B` and on the coefficients, and any two points
of `B × S` with the same first coordinate are related by the action. -/
structure IsFreeSlice (O : Opens (Space s T)) (B : Set E) (S : Set T) : Prop where
  isOpen_left : IsOpen B
  convex_left : Convex ℝ B
  subset_left : B ⊆ s
  isOpen_right : IsOpen S
  mem : ∀ (γ : Γ) (σ x : Space s T), σ.1.1 ∈ B → σ.2 ∈ S → actRel act γ σ x → x ∈ O
  cover : ∀ x ∈ O, ∃ (γ : Γ) (σ : Space s T), σ.1.1 ∈ B ∧ σ.2 ∈ S ∧ actRel act γ σ x
  free : ∀ (γ : Γ) (σ σ' : Space s T), σ.1.1 ∈ B → σ.2 ∈ S → σ'.1.1 ∈ B → σ'.2 ∈ S →
    actRel act γ σ σ' → ρ γ = 1 ∧ ∀ z ∈ B, act γ z = z
  vertical : ∀ σ σ' : Space s T, σ.1 = σ'.1 → σ.1.1 ∈ B → σ.2 ∈ S → σ'.2 ∈ S →
    ∃ γ : Γ, actRel act γ σ σ'

variable [ContinuousConstSMul Γ T]

include hact in
/-- A closed equivariant form of positive degree on an open set with a free slice is the exterior
derivative of an equivariant smooth form. -/
theorem exists_primitive_of_isFreeSlice [CompleteSpace F] (hs : IsOpen s) {q : ℕ}
    {O : Opens (Space s T)} {B : Set E} {S : Set T} (hsl : IsFreeSlice act ρ O B S)
    {c : O → Alt (q + 1)} (hc : IsSmooth O c) (hcd : formDeriv O c = 0)
    (hce : ∀ (γ : Γ) (x y : O), actRel act γ x.1 y.1 →
      c y = transform (actInv act) (actCoeff ρ) (q + 1) γ y.1 (c x)) :
    ∃ g : O → Alt q, IsSmooth O g ∧
      (∀ (γ : Γ) (x y : O), actRel act γ x.1 y.1 →
        g y = transform (actInv act) (actCoeff ρ) q γ y.1 (g x)) ∧
      formDeriv O g = c := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
  · have hO (x : O) : False := by
      obtain ⟨γ, σ, -, hσS, -⟩ := hsl.cover x.1 x.2
      rw [hS] at hσS
      exact hσS
    exact ⟨0, fun x => (hO x).elim, fun _ x _ _ => (hO x).elim, funext fun x => (hO x).elim⟩
  have hB := hsl.isOpen_left
  have hBs := hsl.subset_left
  have hmemO (σ : Space s T) (h1 : σ.1.1 ∈ B) (h2 : σ.2 ∈ S) : σ ∈ O :=
    hsl.mem 1 σ σ h1 h2 (actRel_one hact σ)
  let base (z : E) (hz : z ∈ B) : Space s T := (⟨z, hBs hz⟩, t₀)
  let φ : E → Alt (q + 1) := slice O c t₀
  have hφ : ContDiffOn ℝ ∞ φ B := fun z hz =>
    (hc.contDiffAt ⟨base z hz, hmemO _ hz ht₀⟩).contDiffWithinAt
  have hφc : EqOn (extDeriv φ) 0 B := fun z hz =>
    congrFun hcd ⟨base z hz, hmemO _ hz ht₀⟩
  obtain ⟨η, hη, hηd⟩ := exists_primitive hB hsl.convex_left hφ hφc
  -- On the slice, `c` does not depend on the second coordinate.
  have hP1 (σ : O) (h1 : σ.1.1.1 ∈ B) (h2 : σ.1.2 ∈ S) : c σ = φ σ.1.1.1 := by
    obtain ⟨δ, hδ⟩ := hsl.vertical (base σ.1.1.1 h1) σ.1 rfl h1 ht₀ h2
    have hfree := hsl.free δ (base σ.1.1.1 h1) σ.1 h1 ht₀ h1 h2 hδ
    rw [hce δ ⟨base σ.1.1.1 h1, hmemO (base σ.1.1.1 h1) h1 ht₀⟩ σ hδ,
      transform_eq_self hact ρ hB hBs hfree.1 hfree.2 h1]
    exact (slice_of_mem O c (hBs h1) (hmemO (base σ.1.1.1 h1) h1 ht₀)).symm
  choose γf σf hσB hσS hσrel using hsl.cover
  let g : O → Alt q := fun x =>
    transform (actInv act) (actCoeff ρ) q (γf x.1 x.2) x.1 (η (σf x.1 x.2).1.1)
  -- The value of `g` does not depend on the chosen slice point.
  have hP2 (x : O) (γ : Γ) (σ : Space s T) (h1 : σ.1.1 ∈ B) (h2 : σ.2 ∈ S)
      (h : actRel act γ σ x.1) : g x = transform (actInv act) (actCoeff ρ) q γ x.1 (η σ.1.1) := by
    have hδ : actRel act ((γf x.1 x.2)⁻¹ * γ) σ (σf x.1 x.2) :=
      actRel_mul hact h (actRel_inv hact (hσrel x.1 x.2))
    have hfree := hsl.free _ _ _ h1 h2 (hσB x.1 x.2) (hσS x.1 x.2) hδ
    have hz : σ.1.1 = (σf x.1 x.2).1.1 := by
      rw [hδ.1]
      exact act_inv_eq_self hact hBs hfree.2 _ (hσB x.1 x.2)
    have hγ : γ = γf x.1 x.2 * ((γf x.1 x.2)⁻¹ * γ) := (mul_inv_cancel_left _ _).symm
    rw [hγ, transform_mul hact ρ hs (hσrel x.1 x.2),
      transform_eq_self hact ρ hB hBs hfree.1 hfree.2 (hσB x.1 x.2), hz]
  -- `g` satisfies the transformation law.
  have hP3 (γ₁ : Γ) (x x' : O) (h : actRel act γ₁ x.1 x'.1) :
      g x' = transform (actInv act) (actCoeff ρ) q γ₁ x'.1 (g x) := by
    rw [hP2 x' (γ₁ * γf x.1 x.2) (σf x.1 x.2) (hσB _ _) (hσS _ _)
      (actRel_mul hact (hσrel _ _) h), transform_mul hact ρ hs h]
  -- `g` is smooth.
  have hP4 : IsSmooth O g := fun x => by
    let γ := γf x.1 x.2
    let V : Set E := s ∩ act γ⁻¹ ⁻¹' B
    let W : Set T := (fun t => γ⁻¹ • t) ⁻¹' S
    have hV : IsOpen V := (hact.smooth γ⁻¹).continuousOn.isOpen_inter_preimage hs hB
    have hW : IsOpen W := hsl.isOpen_right.preimage (continuous_const_smul γ⁻¹)
    have hpt (z : E) (hz : z ∈ V) (t : T) :
        actRel act γ (smulPt hact γ⁻¹ (⟨z, hz.1⟩, t)) (⟨z, hz.1⟩, t) :=
      ⟨rfl, (smul_inv_smul γ t).symm⟩
    have hbox : IsBox O V W :=
      ⟨hV, hW, fun z hz => ⟨hz.1, fun t ht =>
        hsl.mem γ (smulPt hact γ⁻¹ (⟨z, hz.1⟩, t)) _ hz.2 ht (hpt z hz t)⟩⟩
    have hxB : act γ⁻¹ x.1.1.1 ∈ B := by
      have h := hσB x.1 x.2
      rw [(hσrel x.1 x.2).1] at h
      exact h
    have hxS : γ⁻¹ • x.1.2 ∈ S := by
      have h := hσS x.1 x.2
      have h' : x.1.2 = γ • (σf x.1 x.2).2 := (hσrel x.1 x.2).2
      rw [h', inv_smul_smul]
      exact h
    refine ⟨V, W, fun z => ((ρ γ).restrictScalars ℝ).compContinuousAlternatingMap
        ((η (act γ⁻¹ z)).compContinuousLinearMap (fderiv ℝ (act γ⁻¹) z)), hbox,
      ⟨x.1.1.2, hxB⟩, hxS, ?_, ?_⟩
    · exact ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F (Fin q))
        ((ρ γ).restrictScalars ℝ)).contDiff.comp_contDiffOn
        (contDiffOn_pullback hV ((hact.smooth γ⁻¹).mono inter_subset_left) (fun z hz => hz.2) hη)
    · intro t ht z hz
      have hmem := hsl.mem γ (smulPt hact γ⁻¹ (⟨z, hz.1⟩, t)) _ hz.2 ht (hpt z hz t)
      rw [slice_of_mem O g hz.1 hmem,
        hP2 ⟨_, hmem⟩ γ (smulPt hact γ⁻¹ (⟨z, hz.1⟩, t)) hz.2 ht (hpt z hz t)]
      rfl
  -- At points of the slice, the derivative of `g` is that of the primitive.
  have hP5 (σ : O) (h1 : σ.1.1.1 ∈ B) (h2 : σ.1.2 ∈ S) :
      formDeriv O g σ = extDeriv η σ.1.1.1 := by
    change extDeriv (slice O g σ.1.2) σ.1.1.1 = _
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [hB.mem_nhds h1] with z hz
    have hmem : ((⟨z, hBs hz⟩, σ.1.2) : Space s T) ∈ O := hmemO _ hz h2
    rw [slice_of_mem O g (hBs hz) hmem, hP2 ⟨_, hmem⟩ 1 ((⟨z, hBs hz⟩, σ.1.2) : Space s T) hz h2 (actRel_one hact _),
      transform_one hact ρ hs]
  refine ⟨g, hP4, hP3, funext fun x => ?_⟩
  have hσO : σf x.1 x.2 ∈ O := hmemO _ (hσB _ _) (hσS _ _)
  rw [formDeriv_transform (actInv act) (actCoeff ρ) (actRT Γ T) hs (fun γ => hact.smooth γ⁻¹)
      hP4 hP3 (γf x.1 x.2) ⟨_, hσO⟩ x (hσrel x.1 x.2),
    hP5 ⟨_, hσO⟩ (hσB _ _) (hσS _ _), hηd (hσB _ _), ← hP1 ⟨_, hσO⟩ (hσB _ _) (hσS _ _),
    ← hce (γf x.1 x.2) ⟨_, hσO⟩ x (hσrel x.1 x.2)]

section Sheaves

variable (hs : IsOpen s) {Y : TopCat.{0}} (p : Space s T ⟶ Y)
  (hr : ∀ (γ : Γ) (x y : Space s T), actRel act γ x y → p x = p y)

variable (act) in
/-- Every point of `Y` has arbitrarily small open neighbourhoods whose inverse images in
`s × T` have free slices. -/
def HasFreeSlices : Prop :=
  ∀ (V : Opens Y) (y : Y), y ∈ V → ∃ W : Opens Y, W ≤ V ∧ y ∈ W ∧
    ∃ (B : Set E) (S : Set T), IsFreeSlice act ρ ((Opens.map p).obj W) B S

/-- The de Rham complex of equivariant forms is exact in positive degrees when the action has
free slices. -/
theorem exact_formDifferential [CompleteSpace F] (hsl : HasFreeSlices act ρ p) (q : ℕ) :
    (ShortComplex.mk
      (formDifferential hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr
        (fun γ => hact.smooth γ⁻¹) q)
      (formDifferential hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr
        (fun γ => hact.smooth γ⁻¹) (q + 1))
      (formDifferential_comp hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr
        (fun γ => hact.smooth γ⁻¹) q)).Exact := by
  refine (TopologicalLocalExactness.exact_iff_locally _).2 fun V c hc y hy => ?_
  obtain ⟨W, hWV, hyW, B, S, hB⟩ := hsl V y hy
  have hle := (Opens.map p).monotone hWV
  have hd : formDeriv _ c.1 = 0 := congrArg Subtype.val hc
  obtain ⟨g, hg, hge, hgd⟩ := exists_primitive_of_isFreeSlice hact ρ hs hB
    (c := fun x => c.1 ⟨x.1, hle x.2⟩)
    ((forms (F := F) s T hs (q + 1)).restrict hle c.2.1)
    (funext fun x => (formDeriv_restrict hs hle c.1 x).trans (congrFun hd ⟨x.1, hle x.2⟩))
    (fun γ x x' h => c.2.2 γ ⟨x.1, hle x.2⟩ ⟨x'.1, hle x'.2⟩ h)
  refine ⟨W, hWV, hyW, ⟨g, hg, hge⟩, ?_⟩
  apply Subtype.ext
  exact hgd

/-- The de Rham complex of equivariant smooth forms resolves the sheaf of equivariant locally
constant functions when the action has free slices. -/
theorem quasiIso_resolution [CompleteSpace F] (hsl : HasFreeSlices act ρ p) :
    QuasiIso (resolution hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr
      (fun γ => hact.smooth γ⁻¹)) :=
  quasiIso_resolution_of_exact hs p (actInv act) (actCoeff ρ) (actRT Γ T) hr
    (fun γ => hact.smooth γ⁻¹) (exact_formDifferential hact ρ hs p hr hsl)

end Sheaves

end Action

end Langlands.Sheaf.Equivariant.SmoothFormExactness
