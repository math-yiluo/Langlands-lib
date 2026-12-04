import Langlands.Analysis.ConvexPoincare
import Langlands.Analysis.SmoothSectionAcyclicity

/-! # Invariant smooth forms on a convex open set compute group cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

section Forms

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exterior derivative commutes with a fixed continuous linear map of coefficients. -/
theorem extDeriv_compContinuousAlternatingMap {G' : Type} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {q : ℕ} (L : F →L[ℝ] G') {α : E → E [⋀^Fin q]→L[ℝ] F} {x : E}
    (hα : DifferentiableAt ℝ α x) :
    extDeriv (fun y => L.compContinuousAlternatingMap (α y)) x =
      L.compContinuousAlternatingMap (extDeriv α x) := by
  have hL : DifferentiableAt ℝ (fun y => L.compContinuousAlternatingMap (α y)) x :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G' (Fin q)) L).differentiableAt.comp
      x hα
  ext v
  rw [extDeriv_apply hL, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    extDeriv_apply hα, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : DifferentiableAt ℝ (fun y => α y (i.removeNth v)) x :=
    (ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).differentiableAt.comp x hα
  rw [map_zsmul]
  congr 1
  have h := (L.hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] G' => T (v i)) h

/-- The pullback of a form along a map. -/
def formPullback {q : ℕ} (f : E → E) (α : E → E [⋀^Fin q]→L[ℝ] F) (x : E) :
    E [⋀^Fin q]→L[ℝ] F :=
  (α (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem contDiffOn_formPullback {q : ℕ} {f : E → E} {α : E → E [⋀^Fin q]→L[ℝ] F} {s t : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hst : MapsTo f s t) (hα : ContDiffOn ℝ ∞ α t) :
    ContDiffOn ℝ ∞ (formPullback f α) s := by
  have hc : ContDiff ℝ ∞ (fun l : E →L[ℝ] E =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM l :
        (E [⋀^Fin q]→L[ℝ] F) →L[ℝ] (E [⋀^Fin q]→L[ℝ] F))) :=
    contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hc.comp_contDiffOn (hf.fderiv_of_isOpen hs (by simp))).clm_apply (hα.comp hf hst)

/-- A family of alternating maps on a finite-dimensional space with values in a
finite-dimensional space is smooth when all its evaluations are smooth. -/
theorem contDiffOn_continuousAlternatingMap_of_apply {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {q : ℕ}
    {f : D → E [⋀^Fin q]→L[ℝ] F} {s : Set D} {n : WithTop ℕ∞}
    (h : ∀ v : Fin q → E, ContDiffOn ℝ n (fun x => f x v) s) : ContDiffOn ℝ n f s := by
  let b := Module.finBasis ℝ E
  let Λ : (E [⋀^Fin q]→L[ℝ] F) →ₗ[ℝ] ((Fin q → Fin (Module.finrank ℝ E)) → F) :=
    { toFun α J := α (fun k => b (J k))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hΛ : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro α β hαβ
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact b.ext_alternating fun J _ => congrFun hαβ J
  obtain ⟨Λ', hΛ'⟩ := Λ.exists_leftInverse_of_injective hΛ
  have hf : f = fun x => LinearMap.toContinuousLinearMap Λ' (Λ (f x)) := by
    funext x
    exact (LinearMap.congr_fun hΛ' (f x)).symm
  rw [hf]
  exact (LinearMap.toContinuousLinearMap Λ').contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun J => h _)

end Forms

section Action

variable {Γ E F : Type} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
variable (τ : Representation ℂ Γ F)
variable {U : Set E} [MulAction Γ U]

/-- The coefficient action as a continuous real-linear map. -/
def coefficientCLM (g : Γ) : F →L[ℝ] F :=
  (LinearMap.toContinuousLinearMap (τ g)).restrictScalars ℝ

theorem coefficientCLM_apply (g : Γ) (y : F) : coefficientCLM τ g y = τ g y := rfl

variable (U) (φ : Γ → E → E)

/-- Transport of a form along the action, twisted by the coefficient action and extended by
zero outside the open set: `(g · α)(x) = τ(g) ∘ α(g⁻¹ x) ∘ D(g⁻¹)(x)`. -/
def formAction {q : ℕ} (g : Γ) (α : E → E [⋀^Fin q]→L[ℝ] F) : E → E [⋀^Fin q]→L[ℝ] F :=
  U.indicator fun x => (coefficientCLM τ g).compContinuousAlternatingMap (formPullback (φ g⁻¹) α x)

variable {U φ}
variable (hU : IsOpen U) (hφ : ∀ g, ContDiffOn ℝ ∞ (φ g) U)
  (hφU : ∀ (g : Γ) (x : U), φ g x = (g • x : U).val)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hφU in
theorem mapsTo_action (g : Γ) : MapsTo (φ g) U U := fun x hx => by
  rw [show x = ((⟨x, hx⟩ : U) : E) from rfl, hφU g ⟨x, hx⟩]
  exact (g • (⟨x, hx⟩ : U)).property

omit [MulAction Γ U] in
theorem formAction_apply_of_mem {q : ℕ} (g : Γ) (α : E → E [⋀^Fin q]→L[ℝ] F) {x : E}
    (hx : x ∈ U) (v : Fin q → E) :
    formAction τ U φ g α x v = τ g (α (φ g⁻¹ x) (fun i => fderiv ℝ (φ g⁻¹) x (v i))) := by
  rw [formAction, indicator_of_mem hx]
  rfl

omit [MulAction Γ U] in
theorem formAction_of_not_mem {q : ℕ} (g : Γ) (α : E → E [⋀^Fin q]→L[ℝ] F) {x : E}
    (hx : x ∉ U) : formAction τ U φ g α x = 0 := by
  rw [formAction, indicator_of_notMem hx]

include hU hφ hφU in
theorem formAction_mem {q : ℕ} (g : Γ) {α : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F)) :
    formAction τ U φ g α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F) := by
  refine ⟨?_, fun x hx => formAction_of_not_mem τ g α hx⟩
  have hp := contDiffOn_formPullback hU (hφ g⁻¹) (mapsTo_action hφU g⁻¹) hα.1
  have hc := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F (Fin q))
    (coefficientCLM τ g)).contDiff.comp_contDiffOn hp
  refine hc.congr fun x hx => ?_
  rw [formAction, indicator_of_mem hx]
  rfl

include hU hφU in
theorem fderiv_action_one {x : E} (hx : x ∈ U) : fderiv ℝ (φ 1) x = ContinuousLinearMap.id ℝ E := by
  have he : φ 1 =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [show y = ((⟨y, hy⟩ : U) : E) from rfl, hφU 1 ⟨y, hy⟩, one_smul]
    rfl
  rw [he.fderiv_eq, fderiv_id]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hφU in
theorem action_mul_apply (g h : Γ) {x : E} (hx : x ∈ U) : φ (g * h) x = φ g (φ h x) := by
  rw [show x = ((⟨x, hx⟩ : U) : E) from rfl, hφU (g * h) ⟨x, hx⟩, hφU h ⟨x, hx⟩, mul_smul]
  exact (hφU g (h • ⟨x, hx⟩)).symm

include hU hφ hφU in
theorem fderiv_action_mul (g h : Γ) {x : E} (hx : x ∈ U) :
    fderiv ℝ (φ (g * h)) x = (fderiv ℝ (φ g) (φ h x)).comp (fderiv ℝ (φ h) x) := by
  have he : φ (g * h) =ᶠ[𝓝 x] φ g ∘ φ h := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact action_mul_apply hφU g h hy
  have hhx : φ h x ∈ U := mapsTo_action hφU h hx
  rw [he.fderiv_eq]
  exact fderiv_comp x (((hφ g).contDiffAt (hU.mem_nhds hhx)).differentiableAt (by simp))
    (((hφ h).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))

/-- The representation of the group on smooth `q`-forms. -/
def formRep (q : ℕ) : Representation ℂ Γ (smoothSections U (E [⋀^Fin q]→L[ℝ] F)) where
  toFun g :=
    { toFun α := ⟨formAction τ U φ g α.val, formAction_mem τ hU hφ hφU g α.property⟩
      map_add' α α' := by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ U
        · ext v
          simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
            formAction_apply_of_mem τ g _ hx, map_add]
        · simp only [Submodule.coe_add, Pi.add_apply, formAction_of_not_mem τ g _ hx, add_zero]
      map_smul' c α := by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ U
        · ext v
          simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
            formAction_apply_of_mem τ g _ hx, map_smul, RingHom.id_apply]
        · simp only [Submodule.coe_smul, Pi.smul_apply, formAction_of_not_mem τ g _ hx,
            smul_zero, RingHom.id_apply] }
  map_one' := by
    apply LinearMap.ext
    intro α
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · ext v
      change formAction τ U φ 1 α.val x v = α.val x v
      rw [formAction_apply_of_mem τ 1 _ hx, inv_one, fderiv_action_one hU hφU hx, map_one,
        Module.End.one_apply]
      rw [show φ 1 x = x by
        rw [show x = ((⟨x, hx⟩ : U) : E) from rfl, hφU 1 ⟨x, hx⟩, one_smul]]
      rfl
    · change formAction τ U φ 1 α.val x = α.val x
      rw [formAction_of_not_mem τ 1 _ hx, α.property.2 x hx]
  map_mul' g h := by
    apply LinearMap.ext
    intro α
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · ext v
      change formAction τ U φ (g * h) α.val x v =
        formAction τ U φ g (formAction τ U φ h α.val) x v
      have hgx : φ g⁻¹ x ∈ U := mapsTo_action hφU g⁻¹ hx
      rw [formAction_apply_of_mem τ _ _ hx, formAction_apply_of_mem τ _ _ hx,
        formAction_apply_of_mem τ _ _ hgx, mul_inv_rev, fderiv_action_mul hU hφ hφU _ _ hx,
        action_mul_apply hφU _ _ hx, map_mul, Module.End.mul_apply]
      rfl
    · change formAction τ U φ (g * h) α.val x = formAction τ U φ g (formAction τ U φ h α.val) x
      rw [formAction_of_not_mem τ _ _ hx, formAction_of_not_mem τ _ _ hx]

theorem formRep_apply (q : ℕ) (g : Γ) (α : smoothSections U (E [⋀^Fin q]→L[ℝ] F)) :
    (formRep τ hU hφ hφU q g α).val = formAction τ U φ g α.val := rfl

/-! ## Exterior derivative and closed forms -/

/-- The exterior derivative on the open set, extended by zero. -/
def formDerivative {q : ℕ} (α : E → E [⋀^Fin q]→L[ℝ] F) : E → E [⋀^Fin (q + 1)]→L[ℝ] F :=
  U.indicator (extDeriv α)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [MulAction Γ U] in
include hU in
theorem formDerivative_eventuallyEq {q : ℕ} (α : E → E [⋀^Fin q]→L[ℝ] F) {x : E} (hx : x ∈ U) :
    formDerivative (U := U) α =ᶠ[𝓝 x] extDeriv α := by
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [formDerivative, indicator_of_mem hy]

omit [FiniteDimensional ℂ F] [MulAction Γ U] in
include hU in
theorem formDerivative_mem {q : ℕ} {α : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F)) :
    formDerivative (U := U) α ∈ smoothSections U (E [⋀^Fin (q + 1)]→L[ℝ] F) := by
  refine ⟨?_, fun x hx => by rw [formDerivative, indicator_of_notMem hx]⟩
  have hd := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).contDiff.comp_contDiffOn
    (hα.1.fderiv_of_isOpen hU (m := ∞) (by simp))
  refine hd.congr fun x hx => ?_
  rw [formDerivative, indicator_of_mem hx]
  rfl

omit [FiniteDimensional ℂ F] [MulAction Γ U] in
include hU in
theorem extDeriv_formDerivative {q : ℕ} {α : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F)) {x : E} (hx : x ∈ U) :
    extDeriv (formDerivative (U := U) α) x = 0 := by
  rw [(formDerivative_eventuallyEq hU α hx).extDeriv_eq]
  exact extDeriv_extDeriv_apply (hα.1.contDiffAt (hU.mem_nhds hx)) (by simp)

omit [FiniteDimensional ℂ F] [MulAction Γ U] in
include hU in
theorem extDeriv_smoothSections_add {q : ℕ} {α α' : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F))
    (hα' : α' ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F)) {x : E} (hx : x ∈ U) :
    extDeriv (α + α') x = extDeriv α x + extDeriv α' x :=
  extDeriv_add ((hα.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hα'.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))

omit [FiniteDimensional ℂ F] [MulAction Γ U] in
include hU in
theorem extDeriv_smoothSections_smul {q : ℕ} (c : ℂ) {α : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F)) {x : E} (hx : x ∈ U) :
    extDeriv (c • α) x = c • extDeriv α x := by
  have h := extDeriv_compContinuousAlternatingMap (c • ContinuousLinearMap.id ℝ F)
    ((hα.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  have he : (fun y => (c • ContinuousLinearMap.id ℝ F).compContinuousAlternatingMap (α y)) =
      c • α := by
    funext y
    ext v
    rfl
  rw [he] at h
  rw [h]
  ext v
  rfl

variable (F) in
/-- Smooth closed `q`-forms on the open set, extended by zero. -/
def closedForms (hU : IsOpen U) (q : ℕ) : Submodule ℂ (E → E [⋀^Fin q]→L[ℝ] F) where
  carrier := {α | α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F) ∧ ∀ x ∈ U, extDeriv α x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun x _ => by
    have h := extDeriv_smul (0 : ℝ) (0 : E → E [⋀^Fin q]→L[ℝ] F) (x := x)
    simpa using h⟩
  add_mem' {α α'} hα hα' := ⟨Submodule.add_mem _ hα.1 hα'.1, fun x hx => by
    rw [extDeriv_smoothSections_add hU hα.1 hα'.1 hx, hα.2 x hx, hα'.2 x hx, add_zero]⟩
  smul_mem' c α hα := ⟨Submodule.smul_mem _ c hα.1, fun x hx => by
    rw [extDeriv_smoothSections_smul hU c hα.1 hx, hα.2 x hx, smul_zero]⟩

omit [FiniteDimensional ℂ F] in
theorem closedForms_le (q : ℕ) :
    closedForms F hU q ≤ smoothSections U (E [⋀^Fin q]→L[ℝ] F) := fun _ h => h.1

include hU hφ hφU in
theorem extDeriv_formAction {q : ℕ} (g : Γ) {α : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F)) {x : E} (hx : x ∈ U) :
    extDeriv (formAction τ U φ g α) x =
      formAction τ U φ g (formDerivative (U := U) α) x := by
  have hgx : φ g⁻¹ x ∈ U := mapsTo_action hφU g⁻¹ hx
  have he : formAction τ U φ g α =ᶠ[𝓝 x]
      fun y => (coefficientCLM τ g).compContinuousAlternatingMap (formPullback (φ g⁻¹) α y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [formAction, indicator_of_mem hy]
  have hp := contDiffOn_formPullback hU (hφ g⁻¹) (mapsTo_action hφU g⁻¹) hα.1
  rw [he.extDeriv_eq, extDeriv_compContinuousAlternatingMap _
    ((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  have hpull := extDeriv_pullback (r := ∞)
    ((hα.1.contDiffAt (hU.mem_nhds hgx)).differentiableAt (by simp))
    ((hφ g⁻¹).contDiffAt (hU.mem_nhds hx)) (by simp)
  change extDeriv (formPullback (φ g⁻¹) α) x = _ at hpull
  rw [hpull, formAction, indicator_of_mem hx, formPullback, formDerivative, indicator_of_mem hgx]

include hU hφ hφU in
theorem formAction_mem_closedForms {q : ℕ} (g : Γ) {α : E → E [⋀^Fin q]→L[ℝ] F}
    (hα : α ∈ closedForms F hU q) : formAction τ U φ g α ∈ closedForms F hU q := by
  refine ⟨formAction_mem τ hU hφ hφU g hα.1, fun x hx => ?_⟩
  rw [extDeriv_formAction τ hU hφ hφU g hα.1 hx]
  ext v
  rw [formAction_apply_of_mem τ g _ hx, formDerivative,
    indicator_of_mem (mapsTo_action hφU g⁻¹ hx), hα.2 _ (mapsTo_action hφU g⁻¹ hx)]
  simp

/-- The representation of the group on smooth closed `q`-forms. -/
def closedFormRep (q : ℕ) : Representation ℂ Γ (closedForms F hU q) where
  toFun g :=
    { toFun α := ⟨formAction τ U φ g α.val, formAction_mem_closedForms τ hU hφ hφU g α.property⟩
      map_add' α α' := by
        have h := congrArg Subtype.val
          ((formRep τ hU hφ hφU q g).map_add ⟨α.val, α.property.1⟩ ⟨α'.val, α'.property.1⟩)
        exact Subtype.ext h
      map_smul' c α := by
        have h := congrArg Subtype.val
          ((formRep τ hU hφ hφU q g).map_smul c ⟨α.val, α.property.1⟩)
        exact Subtype.ext h }
  map_one' := by
    apply LinearMap.ext
    intro α
    have h := congrArg Subtype.val
      (LinearMap.congr_fun ((formRep τ hU hφ hφU q).map_one) ⟨α.val, α.property.1⟩)
    exact Subtype.ext h
  map_mul' g h := by
    apply LinearMap.ext
    intro α
    have h' := congrArg Subtype.val
      (LinearMap.congr_fun ((formRep τ hU hφ hφU q).map_mul g h) ⟨α.val, α.property.1⟩)
    exact Subtype.ext h'

/-- Inclusion of closed forms into all forms. -/
def closedFormInclusion (q : ℕ) :
    Rep.of (closedFormRep τ hU hφ hφU q) ⟶ Rep.of (formRep τ hU hφ hφU q) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Submodule.inclusion (closedForms_le hU q)) fun _ _ => rfl)

/-- The exterior derivative as a morphism from forms to closed forms of one degree higher. -/
def formDerivativeHom (q : ℕ) :
    Rep.of (formRep τ hU hφ hφU q) ⟶ Rep.of (closedFormRep τ hU hφ hφU (q + 1)) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    { toFun α := ⟨formDerivative (U := U) α.val,
        formDerivative_mem hU α.property, fun x hx => extDeriv_formDerivative hU α.property hx⟩
      map_add' α α' := by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ U
        · change formDerivative (U := U) (α.val + α'.val) x =
            formDerivative (U := U) α.val x + formDerivative (U := U) α'.val x
          simp only [formDerivative, indicator_of_mem hx]
          exact extDeriv_smoothSections_add hU α.property α'.property hx
        · change formDerivative (U := U) (α.val + α'.val) x =
            formDerivative (U := U) α.val x + formDerivative (U := U) α'.val x
          simp only [formDerivative, indicator_of_notMem hx, add_zero]
      map_smul' c α := by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ U
        · change formDerivative (U := U) (c • α.val) x = c • formDerivative (U := U) α.val x
          simp only [formDerivative, indicator_of_mem hx]
          exact extDeriv_smoothSections_smul hU c α.property hx
        · change formDerivative (U := U) (c • α.val) x = c • formDerivative (U := U) α.val x
          simp only [formDerivative, indicator_of_notMem hx, smul_zero] }
    fun g α => by
      apply Subtype.ext
      funext x
      change formDerivative (U := U) (formAction τ U φ g α.val) x =
        formAction τ U φ g (formDerivative (U := U) α.val) x
      by_cases hx : x ∈ U
      · rw [formDerivative, indicator_of_mem hx]
        exact extDeriv_formAction τ hU hφ hφU g α.property hx
      · rw [formDerivative, indicator_of_notMem hx, formAction_of_not_mem τ g _ hx])

variable (hc : Convex ℝ U) (h0 : (0 : E) ∈ U)

include hc h0 in
theorem formDerivativeHom_surjective [CompleteSpace F] (q : ℕ) :
    Function.Surjective (formDerivativeHom τ hU hφ hφU q).hom := by
  intro ψ
  obtain ⟨η, hη, hd⟩ := exists_primitive_of_convex hU hc h0 ψ.property.1.1
    (fun x hx => ψ.property.2 x hx)
  have hmem : U.indicator η ∈ smoothSections U (E [⋀^Fin q]→L[ℝ] F) := by
    refine ⟨hη.congr fun x hx => indicator_of_mem hx η, fun x hx => indicator_of_notMem hx η⟩
  refine ⟨⟨U.indicator η, hmem⟩, ?_⟩
  apply Subtype.ext
  funext x
  change formDerivative (U := U) (U.indicator η) x = ψ.val x
  by_cases hx : x ∈ U
  · have he : U.indicator η =ᶠ[𝓝 x] η := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact indicator_of_mem hy η
    rw [formDerivative, indicator_of_mem hx, he.extDeriv_eq]
    exact hd hx
  · rw [formDerivative, indicator_of_notMem hx]
    exact (ψ.property.1.2 x hx).symm

theorem closedFormInclusion_comp_formDerivativeHom (q : ℕ) :
    closedFormInclusion τ hU hφ hφU q ≫ formDerivativeHom τ hU hφ hφU q = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro α
  apply Subtype.ext
  funext x
  change formDerivative (U := U) α.val x = 0
  by_cases hx : x ∈ U
  · rw [formDerivative, indicator_of_mem hx]
    exact α.property.2 x hx
  · rw [formDerivative, indicator_of_notMem hx]

include hc h0 in
theorem formResolution_shortExact [CompleteSpace F] (q : ℕ) :
    (ShortComplex.mk (closedFormInclusion τ hU hφ hφU q) (formDerivativeHom τ hU hφ hφU q)
      (closedFormInclusion_comp_formDerivativeHom τ hU hφ hφU q)).ShortExact where
  exact := (forget₂ (Rep ℂ Γ) (ModuleCat ℂ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun α hα => by
      have hz : formDerivative (U := U) α.val = 0 := congrArg Subtype.val hα
      refine ⟨⟨α.val, α.property, fun x hx => ?_⟩, rfl⟩
      have h := congrFun hz x
      rwa [formDerivative, indicator_of_mem hx] at h
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  epi_g := (Rep.epi_iff_surjective _).2 (formDerivativeHom_surjective τ hU hφ hφU hc h0 q)

/-! ## Acyclicity, constants and the comparison -/

/-- The form representations are acyclic in positive degrees when the action admits
smooth orbit cutoffs. -/
theorem groupCohomology_isZero_formRep (w : SmoothOrbitCutoff Γ U) (q n : ℕ) :
    IsZero (groupCohomology (Rep.of (formRep τ hU hφ hφU q)) (n + 1)) := by
  refine groupCohomology_isZero_succ_smoothSections (formRep τ hU hφ hφU q) w hU
    (fun g x =>
      { toFun := fun α => (coefficientCLM τ g).compContinuousAlternatingMap
          (α.compContinuousLinearMap (fderiv ℝ (φ g⁻¹) x))
        map_add' := fun α β => by
          ext v
          simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
            ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.add_apply, map_add]
        map_smul' := fun c α => by
          ext v
          simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
            ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.smul_apply, coefficientCLM_apply, map_smul,
            RingHom.id_apply] })
    (fun g a x => ?_) n
  ext v
  rw [formRep_apply, formAction_apply_of_mem τ g _ x.property, hφU g⁻¹ x]
  rfl

include hU hc in
omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [MulAction Γ U] in
/-- A smooth `0`-form with vanishing exterior derivative on a convex open set is constant
there. -/
theorem eq_of_extDeriv_eq_zero {α : E → E [⋀^Fin 0]→L[ℝ] F} (hα : ContDiffOn ℝ ∞ α U)
    (hd : ∀ x ∈ U, extDeriv α x = 0) {x y : E} (hx : x ∈ U) (hy : y ∈ U) : α x = α y := by
  let f : E → F := fun z => α z Fin.elim0
  have hαf : α = fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f z) := by
    funext z
    ext v
    rw [Subsingleton.elim v Fin.elim0]
    rfl
  have hf : ContDiffOn ℝ ∞ f U :=
    (ContinuousAlternatingMap.apply ℝ E F Fin.elim0).contDiff.comp_contDiffOn hα
  have hzero : U.EqOn (fderiv ℝ f) 0 := by
    intro z hz
    have h := hd z hz
    rw [hαf, extDeriv_constOfIsEmpty] at h
    ext w
    have h' := congrArg (fun T : E [⋀^Fin 1]→L[ℝ] F => T (fun _ => w)) h
    simpa using h'
  have hc' : f x = f y :=
    hU.is_const_of_fderiv_eq_zero hc.isPreconnected (hf.differentiableOn (by simp)) hzero hx hy
  rw [hαf]
  simp only [hc']

/-- The constant `0`-form with value `v` on the open set, extended by zero. -/
def constForm (v : F) : E → E [⋀^Fin 0]→L[ℝ] F :=
  U.indicator fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] [MulAction Γ U] in
theorem constForm_apply_of_mem (v : F) {x : E} (hx : x ∈ U) (u : Fin 0 → E) :
    constForm (U := U) v x u = v := by
  rw [constForm, indicator_of_mem hx]
  rfl

omit [FiniteDimensional ℂ F] [MulAction Γ U] in
include hU in
theorem constForm_mem (v : F) : constForm (U := U) v ∈ closedForms F hU 0 := by
  refine ⟨⟨contDiffOn_const.congr fun x hx => indicator_of_mem hx _,
    fun x hx => indicator_of_notMem hx _⟩, fun x hx => ?_⟩
  have he : constForm (U := U) v =ᶠ[𝓝 x]
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) v := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [constForm, indicator_of_mem hy]
  rw [he.extDeriv_eq, extDeriv_constOfIsEmpty (f := fun _ => v), fderiv_const_apply]
  ext u
  simp

include hc h0 in
/-- On a convex open set containing `0`, the closed `0`-forms are the constants. -/
def closedFormsZeroEquiv : F ≃ₗ[ℂ] closedForms F hU 0 where
  toFun v := ⟨constForm (U := U) v, constForm_mem hU v⟩
  invFun α := α.val 0 Fin.elim0
  map_add' v w := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · ext u
      change constForm (U := U) (v + w) x u = constForm (U := U) v x u + constForm (U := U) w x u
      rw [constForm_apply_of_mem _ hx, constForm_apply_of_mem _ hx, constForm_apply_of_mem _ hx]
    · change constForm (U := U) (v + w) x = constForm (U := U) v x + constForm (U := U) w x
      simp only [constForm, indicator_of_notMem hx, add_zero]
  map_smul' c v := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · ext u
      change constForm (U := U) (c • v) x u = c • constForm (U := U) v x u
      rw [constForm_apply_of_mem _ hx, constForm_apply_of_mem _ hx]
    · change constForm (U := U) (c • v) x = c • constForm (U := U) v x
      simp only [constForm, indicator_of_notMem hx, smul_zero]
  left_inv v := constForm_apply_of_mem v h0 _
  right_inv α := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · ext u
      change constForm (U := U) (α.val 0 Fin.elim0) x u = α.val x u
      rw [constForm_apply_of_mem _ hx, eq_of_extDeriv_eq_zero hU hc α.property.1.1 α.property.2
        hx h0, Subsingleton.elim u Fin.elim0]
    · change constForm (U := U) (α.val 0 Fin.elim0) x = α.val x
      rw [constForm, indicator_of_notMem hx, α.property.1.2 x hx]

include hc h0 in
/-- The coefficient representation is isomorphic to the representation on closed `0`-forms. -/
def constFormIso : Rep.of τ ≅ Rep.of (closedFormRep τ hU hφ hφU 0) :=
  Rep.mkIso (Representation.Equiv.mk (closedFormsZeroEquiv hU hc h0) fun g => by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · ext u
      change constForm (U := U) (τ g v) x u = formAction τ U φ g (constForm (U := U) v) x u
      rw [formAction_apply_of_mem τ g _ hx, constForm_apply_of_mem _ hx,
        constForm_apply_of_mem _ (mapsTo_action hφU g⁻¹ hx)]
    · change constForm (U := U) (τ g v) x = formAction τ U φ g (constForm (U := U) v) x
      rw [formAction_of_not_mem τ g _ hx, constForm, indicator_of_notMem hx])

include hc h0 in
/-- Positive-degree group cohomology of the coefficients is computed by invariant smooth
closed forms modulo exterior derivatives of invariant smooth forms. -/
theorem nonempty_groupCohomologyEquivInvariantForms (w : SmoothOrbitCutoff Γ U) (q : ℕ) :
    Nonempty (groupCohomology (Rep.of τ) (q + 1) ≃ₗ[ℂ]
      (closedFormRep τ hU hφ hφU (q + 1)).invariants ⧸
        LinearMap.range ((Rep.invariantsFunctor ℂ Γ).map (formDerivativeHom τ hU hφ hφU q)).hom) := by
  have := FiniteDimensional.complete ℂ F
  obtain ⟨e⟩ := nonempty_groupCohomologyEquivInvariantResolution
    (fun i => Rep.of (closedFormRep τ hU hφ hφU i)) (fun i => Rep.of (formRep τ hU hφ hφU i))
    (fun i => closedFormInclusion τ hU hφ hφU i) (fun i => formDerivativeHom τ hU hφ hφU i)
    (fun i => closedFormInclusion_comp_formDerivativeHom τ hU hφ hφU i)
    (fun i => formResolution_shortExact τ hU hφ hφU hc h0 i)
    (fun i n => groupCohomology_isZero_formRep τ hU hφ hφU w i n) q
  exact ⟨((groupCohomology.functor ℂ Γ (q + 1)).mapIso
    (constFormIso τ hU hφ hφU hc h0)).toLinearEquiv.trans e⟩

include hc h0 in
/-- Degree-zero group cohomology of the coefficients is the space of invariant closed
`0`-forms. -/
theorem nonempty_groupCohomologyZeroEquivInvariantForms :
    Nonempty (groupCohomology (Rep.of τ) 0 ≃ₗ[ℂ] (closedFormRep τ hU hφ hφU 0).invariants) :=
  ⟨(((groupCohomology.functor ℂ Γ 0).mapIso (constFormIso τ hU hφ hφU hc h0)) ≪≫
    groupCohomology.H0Iso _).toLinearEquiv⟩

end Action

end Langlands.Analysis
