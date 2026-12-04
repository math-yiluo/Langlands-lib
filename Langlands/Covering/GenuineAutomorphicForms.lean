import Langlands.Global.ArchimedeanEnvelopingAction
import Langlands.Global.ArchimedeanEnvelopingSupportProof
import Langlands.Global.ArchimedeanCompact
import Langlands.Global.AdelicRepresentationHeight
import Langlands.Representation.FiniteVectors
import Langlands.Representation.Whittaker.Algebraic

/-!
# Genuine automorphic forms on a topological cover of the adelic general linear group

Let `p : E →* GL_r(𝔸_K)` be a homomorphism from a topological group. A function `φ : E → ℂ`
has an archimedean slice `h` at `e` when, for all `y` near the identity of `E` lying over an
archimedean element `x`, `φ (e * y) = h x`. Smooth functions have smooth slices at every point;
the enveloping algebra of the archimedean Lie algebra acts through the slices. With these
derivatives the module defines centre finiteness, finiteness under the preimage of the standard
maximal compact subgroup, finite level, moderate and uniform moderate growth, and the two
standard notions of genuine automorphic forms.
-/

noncomputable section
universe u v w

open Filter Topology Langlands.Global

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]

variable (p : E →* AdelicGL K r)

/-- `h` is an archimedean slice of `φ` at `e`: every `y` near the identity of `E` that lies
over the image of an archimedean element `x` satisfies `φ (e * y) = h x`. -/
def IsArchimedeanSlice (φ : E → ℂ) (e : E) (h : InfiniteAdelicGL K r → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 (1 : E), ∀ x : InfiniteAdelicGL K r,
    p y = AdelicGL.ofInfinite K r x → φ (e * y) = h x

/-- Smoothness in the archimedean directions: at every point there is a slice which is a smooth
function on the archimedean group. -/
def IsArchimedeanSmooth (φ : E → ℂ) : Prop :=
  ∀ e, ∃ h : ArchimedeanGL.SmoothFunctions K r, IsArchimedeanSlice p φ e h.val

open Classical in
/-- The derivative of `φ` by an element `D` of the enveloping algebra: the value at the
identity of `D` applied to a smooth slice of `φ` at `e`, and zero when there is none.
`envelopingDerivative_eq_of_slice` shows that the value does not depend on the slice. -/
def envelopingDerivative (D : ArchimedeanGL.EnvelopingAlgebra K r) (φ : E → ℂ) (e : E) : ℂ :=
  if hφ : ∃ h : ArchimedeanGL.SmoothFunctions K r, IsArchimedeanSlice p φ e h.val then
    (ArchimedeanGL.envelopingAction K r D hφ.choose).val 1
  else 0

/-- Finiteness under the centre of the enveloping algebra: the derivatives of `φ` by central
elements span a finite-dimensional space of functions. -/
def IsCenterFinite (φ : E → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
    envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) φ))

/-- The preimage in `E` of the standard maximal compact subgroup of the archimedean group. -/
def infiniteCompactPreimage : Subgroup E :=
  ((standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom).comap p

/-- Right translates of `φ` by the preimage of the standard maximal compact subgroup span a
finite-dimensional space. -/
def IsInfiniteCompactFinite (φ : E → ℂ) : Prop :=
  FiniteVectors.IsFiniteVector
    ((Whittaker.rightTranslation ℂ E).comp (infiniteCompactPreimage p).subtype) φ

/-- Finite level: `φ` is right invariant under every element of a neighbourhood of the identity
of `E` whose image has trivial archimedean component. -/
def HasFiniteLevel (φ : E → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 (1 : E), AdelicGL.infinite K r (p y) = 1 → ∀ e, φ (e * y) = φ e

/-- Moderate growth for the adelic matrix height of the image. -/
def HasModerateGrowth (φ : E → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ e, ‖φ e‖ ≤ C * AdelicMatrixHeight.height K r (p e) ^ d

/-- Uniform moderate growth: one exponent bounds every enveloping derivative. -/
def HasUniformModerateGrowth (φ : E → ℂ) : Prop :=
  ∃ d : ℕ, ∀ D : ArchimedeanGL.EnvelopingAlgebra K r, ∃ C : ℝ, 0 ≤ C ∧
    ∀ e, ‖envelopingDerivative p D φ e‖ ≤ C * AdelicMatrixHeight.height K r (p e) ^ d

/-- Genuine functions for a coefficient embedding `ι` and a character `ε` of its source. -/
def IsGenuine {A : Type w} [Group A] (ι : A →* E) (ε : A →* ℂˣ) (φ : E → ℂ) : Prop :=
  ∀ a e, φ (ι a * e) = (ε a : ℂ) * φ e

/-- Left invariance under a lift of the rational points. -/
def IsRationalInvariant (s : RationalGL K r →* E) (φ : E → ℂ) : Prop :=
  ∀ γ e, φ (s γ * e) = φ e

section Slices

variable {p}

/-- When `p` is an open map, two archimedean slices of `φ` at `e` agree near the identity. -/
theorem IsArchimedeanSlice.eventuallyEq (hp : IsOpenMap p) {φ : E → ℂ} {e : E}
    {h₁ h₂ : InfiniteAdelicGL K r → ℂ} (H₁ : IsArchimedeanSlice p φ e h₁)
    (H₂ : IsArchimedeanSlice p φ e h₂) : h₁ =ᶠ[𝓝 1] h₂ := by
  obtain ⟨t, ht, hto, h1t⟩ := mem_nhds_iff.mp (H₁.and H₂)
  have hmem : p '' t ∈ 𝓝 (AdelicGL.ofInfinite K r 1) := by
    rw [map_one]
    exact (hp t hto).mem_nhds ⟨1, h1t, map_one p⟩
  filter_upwards [(AdelicGL.ofInfinite K r).continuous.continuousAt.preimage_mem_nhds hmem]
    with x hx
  obtain ⟨y, hyt, hyx⟩ := hx
  exact ((ht hyt).1 x hyx).symm.trans ((ht hyt).2 x hyx)

theorem IsArchimedeanSlice.add {φ₁ φ₂ : E → ℂ} {e : E} {h₁ h₂ : InfiniteAdelicGL K r → ℂ}
    (H₁ : IsArchimedeanSlice p φ₁ e h₁) (H₂ : IsArchimedeanSlice p φ₂ e h₂) :
    IsArchimedeanSlice p (φ₁ + φ₂) e (h₁ + h₂) := by
  filter_upwards [H₁, H₂] with y hy₁ hy₂ x hx
  simp only [Pi.add_apply, hy₁ x hx, hy₂ x hx]

theorem IsArchimedeanSlice.smul (c : ℂ) {φ : E → ℂ} {e : E} {h : InfiniteAdelicGL K r → ℂ}
    (H : IsArchimedeanSlice p φ e h) : IsArchimedeanSlice p (c • φ) e (c • h) := by
  filter_upwards [H] with y hy x hx
  simp only [Pi.smul_apply, hy x hx]

theorem isArchimedeanSlice_zero (e : E) : IsArchimedeanSlice p (0 : E → ℂ) e 0 :=
  Filter.Eventually.of_forall fun _ _ _ => rfl

theorem IsArchimedeanSmooth.add {φ₁ φ₂ : E → ℂ} (H₁ : IsArchimedeanSmooth p φ₁)
    (H₂ : IsArchimedeanSmooth p φ₂) : IsArchimedeanSmooth p (φ₁ + φ₂) := fun e => by
  obtain ⟨h₁, hh₁⟩ := H₁ e
  obtain ⟨h₂, hh₂⟩ := H₂ e
  exact ⟨h₁ + h₂, hh₁.add hh₂⟩

theorem IsArchimedeanSmooth.smul (c : ℂ) {φ : E → ℂ} (H : IsArchimedeanSmooth p φ) :
    IsArchimedeanSmooth p (c • φ) := fun e => by
  obtain ⟨h, hh⟩ := H e
  exact ⟨c • h, hh.smul c⟩

theorem isArchimedeanSmooth_zero : IsArchimedeanSmooth p (0 : E → ℂ) :=
  fun e => ⟨0, isArchimedeanSlice_zero e⟩

/-- Enveloping derivatives at a point depend only on the germ of the function there. -/
theorem envelopingAction_apply_eq_of_eventuallyEq (D : ArchimedeanGL.EnvelopingAlgebra K r)
    {f₁ f₂ : ArchimedeanGL.SmoothFunctions K r} {x : InfiniteAdelicGL K r}
    (hf : f₁.val =ᶠ[𝓝 x] f₂.val) :
    (ArchimedeanGL.envelopingAction K r D f₁).val x =
      (ArchimedeanGL.envelopingAction K r D f₂).val x := by
  have h0 : (f₁ - f₂).val =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf] with y hy
    change f₁.val y - f₂.val y = 0
    rw [hy, sub_self]
  have hx : x ∉ tsupport (f₁ - f₂).val := notMem_tsupport_iff_eventuallyEq.mpr h0
  have hD := image_eq_zero_of_notMem_tsupport
    (fun hmem => hx (ArchimedeanGL.envelopingSupport K r D (f₁ - f₂) hmem))
  rw [map_sub] at hD
  exact sub_eq_zero.mp hD

/-- The enveloping derivative of `φ` at `e` is computed by any smooth slice of `φ` at `e`. -/
theorem envelopingDerivative_eq_of_slice (hp : IsOpenMap p)
    (D : ArchimedeanGL.EnvelopingAlgebra K r) {φ : E → ℂ} {e : E}
    {h : ArchimedeanGL.SmoothFunctions K r} (hh : IsArchimedeanSlice p φ e h.val) :
    envelopingDerivative p D φ e = (ArchimedeanGL.envelopingAction K r D h).val 1 := by
  have hφ : ∃ h : ArchimedeanGL.SmoothFunctions K r, IsArchimedeanSlice p φ e h.val := ⟨h, hh⟩
  unfold envelopingDerivative
  simp only [hφ, ↓reduceDIte]
  exact envelopingAction_apply_eq_of_eventuallyEq D (hφ.choose_spec.eventuallyEq hp hh)

theorem envelopingDerivative_add (hp : IsOpenMap p) (D : ArchimedeanGL.EnvelopingAlgebra K r)
    {φ₁ φ₂ : E → ℂ} (H₁ : IsArchimedeanSmooth p φ₁) (H₂ : IsArchimedeanSmooth p φ₂) :
    envelopingDerivative p D (φ₁ + φ₂) =
      envelopingDerivative p D φ₁ + envelopingDerivative p D φ₂ := by
  funext e
  obtain ⟨h₁, hh₁⟩ := H₁ e
  obtain ⟨h₂, hh₂⟩ := H₂ e
  rw [Pi.add_apply, envelopingDerivative_eq_of_slice hp D hh₁,
    envelopingDerivative_eq_of_slice hp D hh₂,
    envelopingDerivative_eq_of_slice hp D (h := h₁ + h₂) (hh₁.add hh₂), map_add]
  rfl

theorem envelopingDerivative_smul (hp : IsOpenMap p) (D : ArchimedeanGL.EnvelopingAlgebra K r)
    (c : ℂ) {φ : E → ℂ} (H : IsArchimedeanSmooth p φ) :
    envelopingDerivative p D (c • φ) = c • envelopingDerivative p D φ := by
  funext e
  obtain ⟨h, hh⟩ := H e
  rw [Pi.smul_apply, envelopingDerivative_eq_of_slice hp D hh,
    envelopingDerivative_eq_of_slice hp D (h := c • h) (hh.smul c), map_smul]
  rfl

theorem envelopingDerivative_zero (hp : IsOpenMap p) (D : ArchimedeanGL.EnvelopingAlgebra K r) :
    envelopingDerivative p D (0 : E → ℂ) = 0 := by
  funext e
  rw [envelopingDerivative_eq_of_slice hp D (h := 0) (isArchimedeanSlice_zero e), map_zero]
  rfl

end Slices

section Closure

variable {p}

theorem IsCenterFinite.add (hp : IsOpenMap p) {φ₁ φ₂ : E → ℂ} (S₁ : IsArchimedeanSmooth p φ₁)
    (S₂ : IsArchimedeanSmooth p φ₂) (H₁ : IsCenterFinite p φ₁) (H₂ : IsCenterFinite p φ₂) :
    IsCenterFinite p (φ₁ + φ₂) := by
  unfold IsCenterFinite at *
  have hle : Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
      envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (φ₁ + φ₂)) ≤
      Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
        envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) φ₁) ⊔
      Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
        envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) φ₂) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [envelopingDerivative_add hp _ S₁ S₂]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨z, rfl⟩)
      (Submodule.subset_span ⟨z, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

theorem IsCenterFinite.smul (hp : IsOpenMap p) (c : ℂ) {φ : E → ℂ}
    (S : IsArchimedeanSmooth p φ) (H : IsCenterFinite p φ) : IsCenterFinite p (c • φ) := by
  unfold IsCenterFinite at *
  have hle : Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
      envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (c • φ)) ≤
      Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
        envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) φ) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [envelopingDerivative_smul hp _ c S]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨z, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

theorem isCenterFinite_zero (hp : IsOpenMap p) : IsCenterFinite p (0 : E → ℂ) := by
  unfold IsCenterFinite
  have hle : Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter K r =>
      envelopingDerivative p (ArchimedeanGL.centerInclusion K r z) (0 : E → ℂ)) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [envelopingDerivative_zero hp]
    exact Submodule.zero_mem _
  exact Submodule.finiteDimensional_of_le hle

omit [TopologicalSpace E] in
theorem IsInfiniteCompactFinite.add {φ₁ φ₂ : E → ℂ} (H₁ : IsInfiniteCompactFinite p φ₁)
    (H₂ : IsInfiniteCompactFinite p φ₂) : IsInfiniteCompactFinite p (φ₁ + φ₂) :=
  FiniteVectors.IsFiniteVector.add H₁ H₂

omit [TopologicalSpace E] in
theorem IsInfiniteCompactFinite.smul (c : ℂ) {φ : E → ℂ} (H : IsInfiniteCompactFinite p φ) :
    IsInfiniteCompactFinite p (c • φ) :=
  FiniteVectors.IsFiniteVector.smul H c

omit [TopologicalSpace E] in
theorem isInfiniteCompactFinite_zero : IsInfiniteCompactFinite p (0 : E → ℂ) :=
  FiniteVectors.isFiniteVector_zero _

theorem HasFiniteLevel.add {φ₁ φ₂ : E → ℂ} (H₁ : HasFiniteLevel p φ₁)
    (H₂ : HasFiniteLevel p φ₂) : HasFiniteLevel p (φ₁ + φ₂) := by
  filter_upwards [H₁, H₂] with y hy₁ hy₂ hy e
  simp only [Pi.add_apply, hy₁ hy e, hy₂ hy e]

theorem HasFiniteLevel.smul (c : ℂ) {φ : E → ℂ} (H : HasFiniteLevel p φ) :
    HasFiniteLevel p (c • φ) := by
  filter_upwards [H] with y hy hy' e
  simp only [Pi.smul_apply, hy hy' e]

theorem hasFiniteLevel_zero : HasFiniteLevel p (0 : E → ℂ) :=
  Filter.Eventually.of_forall fun _ _ _ => rfl

omit [TopologicalSpace E] in
theorem HasModerateGrowth.add (hr : 0 < r) {φ₁ φ₂ : E → ℂ} (H₁ : HasModerateGrowth p φ₁)
    (H₂ : HasModerateGrowth p φ₂) : HasModerateGrowth p (φ₁ + φ₂) := by
  obtain ⟨C₁, hC₁, d₁, h₁⟩ := H₁
  obtain ⟨C₂, hC₂, d₂, h₂⟩ := H₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max d₁ d₂, fun e => ?_⟩
  have hH := AdelicMatrixHeight.one_le_height K r hr (p e)
  calc ‖(φ₁ + φ₂) e‖ ≤ ‖φ₁ e‖ + ‖φ₂ e‖ := norm_add_le _ _
    _ ≤ C₁ * AdelicMatrixHeight.height K r (p e) ^ d₁ +
        C₂ * AdelicMatrixHeight.height K r (p e) ^ d₂ := add_le_add (h₁ e) (h₂ e)
    _ ≤ C₁ * AdelicMatrixHeight.height K r (p e) ^ max d₁ d₂ +
        C₂ * AdelicMatrixHeight.height K r (p e) ^ max d₁ d₂ := by
      gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
    _ = (C₁ + C₂) * AdelicMatrixHeight.height K r (p e) ^ max d₁ d₂ := by ring

omit [TopologicalSpace E] in
theorem HasModerateGrowth.smul (c : ℂ) {φ : E → ℂ} (H : HasModerateGrowth p φ) :
    HasModerateGrowth p (c • φ) := by
  obtain ⟨C, hC, d, h⟩ := H
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, d, fun e => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h e) (norm_nonneg c)

omit [TopologicalSpace E] in
theorem hasModerateGrowth_zero : HasModerateGrowth p (0 : E → ℂ) :=
  ⟨0, le_rfl, 0, fun e => by simp⟩

theorem HasUniformModerateGrowth.add (hr : 0 < r) (hp : IsOpenMap p) {φ₁ φ₂ : E → ℂ}
    (S₁ : IsArchimedeanSmooth p φ₁) (S₂ : IsArchimedeanSmooth p φ₂)
    (H₁ : HasUniformModerateGrowth p φ₁) (H₂ : HasUniformModerateGrowth p φ₂) :
    HasUniformModerateGrowth p (φ₁ + φ₂) := by
  obtain ⟨d₁, h₁⟩ := H₁
  obtain ⟨d₂, h₂⟩ := H₂
  refine ⟨max d₁ d₂, fun D => ?_⟩
  obtain ⟨C₁, hC₁, k₁⟩ := h₁ D
  obtain ⟨C₂, hC₂, k₂⟩ := h₂ D
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun e => ?_⟩
  have hH := AdelicMatrixHeight.one_le_height K r hr (p e)
  rw [envelopingDerivative_add hp D S₁ S₂]
  calc ‖(envelopingDerivative p D φ₁ + envelopingDerivative p D φ₂) e‖
      ≤ ‖envelopingDerivative p D φ₁ e‖ + ‖envelopingDerivative p D φ₂ e‖ := norm_add_le _ _
    _ ≤ C₁ * AdelicMatrixHeight.height K r (p e) ^ d₁ +
        C₂ * AdelicMatrixHeight.height K r (p e) ^ d₂ := add_le_add (k₁ e) (k₂ e)
    _ ≤ C₁ * AdelicMatrixHeight.height K r (p e) ^ max d₁ d₂ +
        C₂ * AdelicMatrixHeight.height K r (p e) ^ max d₁ d₂ := by
      gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
    _ = (C₁ + C₂) * AdelicMatrixHeight.height K r (p e) ^ max d₁ d₂ := by ring

theorem HasUniformModerateGrowth.smul (hp : IsOpenMap p) (c : ℂ) {φ : E → ℂ}
    (S : IsArchimedeanSmooth p φ) (H : HasUniformModerateGrowth p φ) :
    HasUniformModerateGrowth p (c • φ) := by
  obtain ⟨d, h⟩ := H
  refine ⟨d, fun D => ?_⟩
  obtain ⟨C, hC, k⟩ := h D
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun e => ?_⟩
  rw [envelopingDerivative_smul hp D c S, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (k e) (norm_nonneg c)

theorem hasUniformModerateGrowth_zero (hp : IsOpenMap p) :
    HasUniformModerateGrowth p (0 : E → ℂ) :=
  ⟨0, fun D => ⟨0, le_rfl, fun e => by simp [envelopingDerivative_zero hp D]⟩⟩

end Closure

variable {A : Type w} [Group A] (ι : A →* E) (ε : A →* ℂˣ) (s : RationalGL K r →* E)

/-- Genuine automorphic forms in the sense of finite vectors under the preimage of the standard
maximal compact subgroup (Borel–Jacquet §4.2; Cogdell, Definition 2.2). -/
def IsGenuineAutomorphicForm (φ : E → ℂ) : Prop :=
  Continuous φ ∧ IsGenuine ι ε φ ∧ IsRationalInvariant s φ ∧ HasFiniteLevel p φ ∧
    IsArchimedeanSmooth p φ ∧ IsInfiniteCompactFinite p φ ∧ IsCenterFinite p φ ∧
      HasModerateGrowth p φ

/-- Smooth genuine automorphic forms, with uniform moderate growth and no finiteness under the
archimedean compact subgroup (Cogdell, Definition 2.3; Takeda 2017, §2). -/
def IsSmoothGenuineAutomorphicForm (φ : E → ℂ) : Prop :=
  Continuous φ ∧ IsGenuine ι ε φ ∧ IsRationalInvariant s φ ∧ HasFiniteLevel p φ ∧
    IsArchimedeanSmooth p φ ∧ IsCenterFinite p φ ∧ HasUniformModerateGrowth p φ


section Spaces

variable {p ι ε s}

omit [TopologicalSpace E] in
theorem IsGenuine.add {φ₁ φ₂ : E → ℂ} (H₁ : IsGenuine ι ε φ₁) (H₂ : IsGenuine ι ε φ₂) :
    IsGenuine ι ε (φ₁ + φ₂) := fun a e => by
  simp only [Pi.add_apply, H₁ a e, H₂ a e, mul_add]

omit [TopologicalSpace E] in
theorem IsGenuine.smul (c : ℂ) {φ : E → ℂ} (H : IsGenuine ι ε φ) : IsGenuine ι ε (c • φ) :=
  fun a e => by
    simp only [Pi.smul_apply, smul_eq_mul, H a e]
    ring

omit [TopologicalSpace E] in
theorem isGenuine_zero : IsGenuine ι ε (0 : E → ℂ) := fun _ _ => by simp

omit [NumberField K] [TopologicalSpace E] in
theorem IsRationalInvariant.add {φ₁ φ₂ : E → ℂ} (H₁ : IsRationalInvariant s φ₁)
    (H₂ : IsRationalInvariant s φ₂) : IsRationalInvariant s (φ₁ + φ₂) := fun γ e => by
  simp only [Pi.add_apply, H₁ γ e, H₂ γ e]

omit [NumberField K] [TopologicalSpace E] in
theorem IsRationalInvariant.smul (c : ℂ) {φ : E → ℂ} (H : IsRationalInvariant s φ) :
    IsRationalInvariant s (c • φ) := fun γ e => by
  simp only [Pi.smul_apply, H γ e]

omit [NumberField K] [TopologicalSpace E] in
theorem isRationalInvariant_zero : IsRationalInvariant s (0 : E → ℂ) := fun _ _ => rfl

variable (p ι ε s)

/-- The space of genuine automorphic forms in the sense of finite vectors under the preimage of
the standard maximal compact subgroup. -/
def genuineAutomorphicForms (hr : 0 < r) (hp : IsOpenMap p) : Submodule ℂ (E → ℂ) where
  carrier := {φ | IsGenuineAutomorphicForm p ι ε s φ}
  add_mem' := fun {_ _} H₁ H₂ =>
    ⟨H₁.1.add H₂.1, H₁.2.1.add H₂.2.1, H₁.2.2.1.add H₂.2.2.1, H₁.2.2.2.1.add H₂.2.2.2.1,
      H₁.2.2.2.2.1.add H₂.2.2.2.2.1, H₁.2.2.2.2.2.1.add H₂.2.2.2.2.2.1,
      H₁.2.2.2.2.2.2.1.add hp H₁.2.2.2.2.1 H₂.2.2.2.2.1 H₂.2.2.2.2.2.2.1,
      H₁.2.2.2.2.2.2.2.add hr H₂.2.2.2.2.2.2.2⟩
  zero_mem' := ⟨continuous_const, isGenuine_zero, isRationalInvariant_zero, hasFiniteLevel_zero,
    isArchimedeanSmooth_zero, isInfiniteCompactFinite_zero, isCenterFinite_zero hp,
    hasModerateGrowth_zero⟩
  smul_mem' := fun c {_} H =>
    ⟨H.1.const_smul c, H.2.1.smul c, H.2.2.1.smul c, H.2.2.2.1.smul c, H.2.2.2.2.1.smul c,
      H.2.2.2.2.2.1.smul c, H.2.2.2.2.2.2.1.smul hp c H.2.2.2.2.1, H.2.2.2.2.2.2.2.smul c⟩

theorem mem_genuineAutomorphicForms (hr : 0 < r) (hp : IsOpenMap p) (φ : E → ℂ) :
    φ ∈ genuineAutomorphicForms p ι ε s hr hp ↔ IsGenuineAutomorphicForm p ι ε s φ :=
  Iff.rfl

/-- The space of smooth genuine automorphic forms. -/
def smoothGenuineAutomorphicForms (hr : 0 < r) (hp : IsOpenMap p) : Submodule ℂ (E → ℂ) where
  carrier := {φ | IsSmoothGenuineAutomorphicForm p ι ε s φ}
  add_mem' := fun {_ _} H₁ H₂ =>
    ⟨H₁.1.add H₂.1, H₁.2.1.add H₂.2.1, H₁.2.2.1.add H₂.2.2.1, H₁.2.2.2.1.add H₂.2.2.2.1,
      H₁.2.2.2.2.1.add H₂.2.2.2.2.1,
      H₁.2.2.2.2.2.1.add hp H₁.2.2.2.2.1 H₂.2.2.2.2.1 H₂.2.2.2.2.2.1,
      H₁.2.2.2.2.2.2.add hr hp H₁.2.2.2.2.1 H₂.2.2.2.2.1 H₂.2.2.2.2.2.2⟩
  zero_mem' := ⟨continuous_const, isGenuine_zero, isRationalInvariant_zero, hasFiniteLevel_zero,
    isArchimedeanSmooth_zero, isCenterFinite_zero hp, hasUniformModerateGrowth_zero hp⟩
  smul_mem' := fun c {_} H =>
    ⟨H.1.const_smul c, H.2.1.smul c, H.2.2.1.smul c, H.2.2.2.1.smul c, H.2.2.2.2.1.smul c,
      H.2.2.2.2.2.1.smul hp c H.2.2.2.2.1, H.2.2.2.2.2.2.smul hp c H.2.2.2.2.1⟩

theorem mem_smoothGenuineAutomorphicForms (hr : 0 < r) (hp : IsOpenMap p) (φ : E → ℂ) :
    φ ∈ smoothGenuineAutomorphicForms p ι ε s hr hp ↔ IsSmoothGenuineAutomorphicForm p ι ε s φ :=
  Iff.rfl

/-- An automorphic subrepresentation: a space of smooth genuine automorphic forms stable under
right translation by `E`. -/
def IsAutomorphicSubrepresentation (hr : 0 < r) (hp : IsOpenMap p) (V : Submodule ℂ (E → ℂ)) :
    Prop :=
  V ≤ smoothGenuineAutomorphicForms p ι ε s hr hp ∧
    ∀ g : E, ∀ φ ∈ V, Whittaker.rightTranslation ℂ E g φ ∈ V

end Spaces

end Langlands.Covering.GenuineAutomorphic
