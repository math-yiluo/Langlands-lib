import Langlands.Representation.Archimedean.OrthogonalGroupAveraging
import Mathlib.MeasureTheory.Integral.Prod

/-! # Products of weighted compact averages -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Archimedean

universe u v

/-- A finite measure and complex weight on a compact parameter space, with a
continuous map into the group on which it is to be integrated. -/
structure CompactAverageKernel (G : Type v) [TopologicalSpace G] where
  space : Type u
  [topology : TopologicalSpace space]
  [compact : CompactSpace space]
  [secondCountable : SecondCountableTopology space]
  [measurable : MeasurableSpace space]
  [borel : BorelSpace space]
  measure : Measure space
  [finite : IsFiniteMeasure measure]
  weight : C(space, ℂ)
  path : C(space, G)

namespace CompactAverageKernel

attribute [instance] topology compact secondCountable measurable borel finite

variable {G : Type v} [TopologicalSpace G]

/-- Use an existing compact measure space and a group-valued map. -/
def ofMap {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (φ : C(X, ℂ)) (g : C(X, G)) : CompactAverageKernel.{u} G where
  space := X
  measure := ν
  weight := φ
  path := g

/-- A point kernel has constant value in the group and total mass one. -/
def point (g : G) : CompactAverageKernel.{u} G :=
  ofMap (Measure.dirac (PUnit.unit : PUnit.{u + 1})) 1 (ContinuousMap.const _ g)

section Multiply

variable [Mul G] [ContinuousMul G]

/-- Product of the parameter spaces, with pointwise product of group elements
and of the scalar weights. -/
def mul (A B : CompactAverageKernel.{u} G) : CompactAverageKernel.{u} G :=
  ofMap (A.measure.prod B.measure)
    ⟨fun z => A.weight z.1 * B.weight z.2,
      (A.weight.continuous.comp continuous_fst).mul (B.weight.continuous.comp continuous_snd)⟩
    ⟨fun z => A.path z.1 * B.path z.2,
      (A.path.continuous.comp continuous_fst).mul (B.path.continuous.comp continuous_snd)⟩

end Multiply

section Action

variable [Monoid G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun p : G × E => ρ p.1 p.2)

/-- Act by the kernel through Bochner averaging. -/
def action (A : CompactAverageKernel.{u} G) : E →L[ℂ] E :=
  compactAverage A.measure (A := fun a => ρ (A.path a))
    (hρ.comp (A.path.continuous.prodMap continuous_id)) A.weight

@[simp]
theorem action_apply (A : CompactAverageKernel.{u} G) (x : E) :
    A.action ρ hρ x = ∫ a, A.weight a • ρ (A.path a) x ∂A.measure := rfl

omit [CompleteSpace E] in
include hρ in
private theorem integrable_actionProfile (A : CompactAverageKernel.{u} G) (x : E) :
    Integrable (fun a => A.weight a • ρ (A.path a) x) A.measure := by
  have h : Continuous (fun a => A.weight a • ρ (A.path a) x) :=
    A.weight.continuous.smul (hρ.comp (A.path.continuous.prodMk continuous_const))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[simp]
theorem action_point (g : G) : (point.{u} g).action ρ hρ = ρ g := by
  ext x
  change (∫ _ : PUnit.{u + 1}, (1 : ℂ) • ρ g x ∂Measure.dirac PUnit.unit) = ρ g x
  rw [integral_dirac' _ _ stronglyMeasurable_const, one_smul]

/-- Multiplication of kernels becomes composition of their integrated actions. -/
theorem action_mul [ContinuousMul G] (A B : CompactAverageKernel.{u} G) :
    (A.mul B).action ρ hρ = A.action ρ hρ * B.action ρ hρ := by
  ext x
  have hInt := integrable_actionProfile ρ hρ (A.mul B) x
  change Integrable (fun z : A.space × B.space =>
    (A.weight z.1 * B.weight z.2) • ρ (A.path z.1 * B.path z.2) x) (A.measure.prod B.measure) at hInt
  change (∫ z : A.space × B.space,
    (A.weight z.1 * B.weight z.2) • ρ (A.path z.1 * B.path z.2) x ∂(A.measure.prod B.measure)) =
    A.action ρ hρ (B.action ρ hρ x)
  rw [integral_prod _ hInt, action_apply]
  apply integral_congr_ae
  filter_upwards [] with a
  simp only [map_mul, mul_apply_eq_comp, mul_smul]
  rw [integral_smul]
  congr 1
  calc
    (∫ b, B.weight b • ρ (A.path a) (ρ (B.path b) x) ∂B.measure) =
        ∫ b, ρ (A.path a) (B.weight b • ρ (B.path b) x) ∂B.measure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun b => ((ρ (A.path a)).map_smul _ _).symm
    _ = ρ (A.path a) (B.action ρ hρ x) :=
      (ρ (A.path a)).integral_comp_comm (integrable_actionProfile ρ hρ B x)

/-- Acting by a finite ordered product of kernels gives the ordered product
of their actions. -/
theorem action_foldr [ContinuousMul G] (L : List (CompactAverageKernel.{u} G)) :
    (L.foldr mul (point (1 : G))).action ρ hρ = (L.map fun A => A.action ρ hρ).prod := by
  induction L with
  | nil => simp
  | cons A L ih => simp only [List.foldr_cons, action_mul, ih, List.map_cons, List.prod_cons]

end Action

section Functionals

variable (A : CompactAverageKernel.{u} G) {S : Set G} [CompactSpace S]
  (hS : Set.range A.path ⊆ S)

private def intoSupport : C(A.space, S) :=
  ⟨fun a => ⟨A.path a, hS (Set.mem_range_self a)⟩, A.path.continuous.subtype_mk _⟩

omit [CompactSpace S] in
private theorem integrable_profile (f : C(S, ℂ)) :
    Integrable (fun a => A.weight a * f (A.intoSupport hS a)) A.measure :=
  (A.weight.continuous.mul (f.continuous.comp (A.intoSupport hS).continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def functionalLinear : C(S, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ a, A.weight a * f (A.intoSupport hS a) ∂A.measure
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (A.integrable_profile hS f) (A.integrable_profile hS g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    simpa only [mul_left_comm, smul_eq_mul] using integral_smul (μ := A.measure) c
      (fun a => A.weight a * f (A.intoSupport hS a))

/-- The bounded functional obtained by integrating continuous functions over
a compact set containing the image of the kernel. -/
def functional : C(S, ℂ) →L[ℂ] ℂ :=
  (A.functionalLinear hS).mkContinuous (‖A.weight‖ * A.measure.real Set.univ) fun f => by
    change ‖∫ a, A.weight a * f (A.intoSupport hS a) ∂A.measure‖ ≤
      (‖A.weight‖ * A.measure.real Set.univ) * ‖f‖
    rw [mul_right_comm]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [] with a
    rw [norm_mul]
    exact mul_le_mul (A.weight.norm_coe_le_norm a) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

end Functionals

section Coefficients

variable [Monoid G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun p : G × E => ρ p.1 p.2)

/-- A coefficient of a continuous action on a set. -/
def coefficient (S : Set G) (x : E) (l : E →L[ℂ] ℂ) : C(S, ℂ) :=
  ⟨fun a => l (ρ a.val x), l.continuous.comp
    (hρ.comp (continuous_subtype_val.prodMk continuous_const))⟩

/-- Integration of a coefficient is the corresponding coefficient of the
integrated operator. -/
theorem functional_coefficient (A : CompactAverageKernel.{u} G) {S : Set G} [CompactSpace S]
    (hS : Set.range A.path ⊆ S) (x : E) (l : E →L[ℂ] ℂ) :
    A.functional hS (coefficient ρ hρ S x l) = l (A.action ρ hρ x) := by
  change (∫ a, A.weight a * l (ρ (A.path a) x) ∂A.measure) = l (A.action ρ hρ x)
  rw [action_apply, ← l.integral_comp_comm (integrable_actionProfile ρ hρ A x)]
  simp only [map_smul, smul_eq_mul]

end Coefficients

end CompactAverageKernel

end Langlands.Archimedean
