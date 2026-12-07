import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Archimedean.IsometryEigenspaces
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.IndexNormal

/-! # Induction of a Hilbert representation from a subgroup of index two

See the paired Markdown.
-/

noncomputable section

open scoped InnerProductSpace
open Topology

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piAssemble piAssemble_apply)

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Subgroup G) (π : H →* (E →L[ℂ] E))

section ExtendByZero

open Classical in
/-- The operators of an action of a subgroup, extended by zero to the whole group. -/
def subgroupExtendByZero (g : G) : E →L[ℂ] E :=
  if hg : g ∈ H then π ⟨g, hg⟩ else 0

local notation "ε" => subgroupExtendByZero H π

theorem subgroupExtendByZero_of_mem {g : G} (hg : g ∈ H) : ε g = π ⟨g, hg⟩ := by
  simp only [subgroupExtendByZero, hg, dite_true]

theorem subgroupExtendByZero_of_not_mem {g : G} (hg : g ∉ H) : ε g = 0 := by
  simp only [subgroupExtendByZero, hg, dite_false]

theorem subgroupExtendByZero_one : ε 1 = 1 := by
  rw [subgroupExtendByZero_of_mem H π H.one_mem]
  exact map_one π

/-- Products of extended operators are extended products as soon as one factor lies in the
subgroup. -/
theorem subgroupExtendByZero_mul_of_mem_left {a : G} (ha : a ∈ H) (b : G) :
    ε a * ε b = ε (a * b) := by
  by_cases hb : b ∈ H
  · rw [subgroupExtendByZero_of_mem H π ha, subgroupExtendByZero_of_mem H π hb,
      subgroupExtendByZero_of_mem H π (H.mul_mem ha hb), ← map_mul]
    rfl
  · rw [subgroupExtendByZero_of_not_mem H π hb,
      subgroupExtendByZero_of_not_mem H π fun h => hb ((H.mul_mem_cancel_left ha).mp h),
      mul_zero]

theorem inner_subgroupExtendByZero (hunit : ∀ (g : H) (x y : E), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {g : G} (hg : g ∈ H) (x y : E) : ⟪ε g x, ε g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [subgroupExtendByZero_of_mem H π hg]
  exact hunit _ x y

variable {H}

/-- The multiplication rule of the induced action: for a subgroup of index two and a point
`r` outside it, `ε u ε v + ε (u r⁻¹) ε (r v) = ε (u v)`. -/
theorem subgroupExtendByZero_index_two (hH : H.index = 2) {r : G} (hr : r ∉ H) (u v : G) :
    ε u * ε v + ε (u * r⁻¹) * ε (r * v) = ε (u * v) := by
  by_cases hu : u ∈ H
  · have hur : u * r⁻¹ ∉ H := fun h =>
      hr (H.inv_mem_iff.mp ((H.mul_mem_cancel_left hu).mp h))
    rw [subgroupExtendByZero_of_not_mem H π hur, zero_mul, add_zero,
      subgroupExtendByZero_mul_of_mem_left H π hu]
  · have hur : u * r⁻¹ ∈ H :=
      (Subgroup.mul_mem_iff_of_index_two hH).mpr
        (iff_of_false hu fun h => hr (H.inv_mem_iff.mp h))
    rw [subgroupExtendByZero_of_not_mem H π hu, zero_mul, zero_add,
      subgroupExtendByZero_mul_of_mem_left H π hur,
      show u * r⁻¹ * (r * v) = u * v by rw [mul_assoc, inv_mul_cancel_left]]

end ExtendByZero

local notation "ε" => subgroupExtendByZero H π
local notation "Ψ" => PiLp 2 (fun _ : Fin 2 => E)
local notation "p₀" => PiLp.proj 2 (fun _ : Fin 2 => E) (0 : Fin 2)
local notation "p₁" => PiLp.proj 2 (fun _ : Fin 2 => E) (1 : Fin 2)

section Operator

/-- The operator of `g` in the action induced from `H` to `G`, on pairs `(x 0, x 1)` of the
values of an induced function at `1` and at `r`:
`(g x) 0 = ε g (x 0) + ε (g r⁻¹) (x 1)` and `(g x) 1 = ε (r g) (x 0) + ε (r g r⁻¹) (x 1)`. -/
def indexTwoInducedOperator (r g : G) : Ψ →L[ℂ] Ψ :=
  piAssemble (Fib := fun _ : Fin 2 => E)
    ![(ε g).comp p₀ + (ε (g * r⁻¹)).comp p₁, (ε (r * g)).comp p₀ + (ε (r * g * r⁻¹)).comp p₁]

theorem indexTwoInducedOperator_apply_zero (r g : G) (x : Ψ) :
    indexTwoInducedOperator H π r g x 0 = ε g (x 0) + ε (g * r⁻¹) (x 1) :=
  rfl

theorem indexTwoInducedOperator_apply_one (r g : G) (x : Ψ) :
    indexTwoInducedOperator H π r g x 1 = ε (r * g) (x 0) + ε (r * g * r⁻¹) (x 1) :=
  rfl

/-- The inclusion `v ↦ (v, 0)`. -/
def indexTwoInclusionZero : E →L[ℂ] Ψ :=
  piAssemble (Fib := fun _ : Fin 2 => E) ![ContinuousLinearMap.id ℂ E, 0]

/-- The inclusion `v ↦ (0, v)`. -/
def indexTwoInclusionOne : E →L[ℂ] Ψ :=
  piAssemble (Fib := fun _ : Fin 2 => E) ![0, ContinuousLinearMap.id ℂ E]

local notation "ι₀" => indexTwoInclusionZero (E := E)
local notation "ι₁" => indexTwoInclusionOne (E := E)

@[simp] theorem indexTwoInclusionZero_apply_zero (v : E) : ι₀ v 0 = v := rfl
@[simp] theorem indexTwoInclusionZero_apply_one (v : E) : ι₀ v 1 = 0 := rfl
@[simp] theorem indexTwoInclusionOne_apply_zero (v : E) : ι₁ v 0 = 0 := rfl
@[simp] theorem indexTwoInclusionOne_apply_one (v : E) : ι₁ v 1 = v := rfl

theorem eq_indexTwoInclusionZero_add (x : Ψ) : x = ι₀ (x 0) + ι₁ (x 1) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x 0 = ι₀ (x 0) 0 + ι₁ (x 1) 0
    simp
  · change x 1 = ι₀ (x 0) 1 + ι₁ (x 1) 1
    simp

variable {H} (hH : H.index = 2) {r : G} (hr : r ∉ H)

include hr in
theorem indexTwoInducedOperator_one : indexTwoInducedOperator H π r 1 = 1 := by
  have hr' : r⁻¹ ∉ H := fun h => hr (H.inv_mem_iff.mp h)
  ext x : 1
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [indexTwoInducedOperator_apply_zero, one_mul, subgroupExtendByZero_one,
      subgroupExtendByZero_of_not_mem H π hr']
    simp
  · rw [indexTwoInducedOperator_apply_one, mul_one, mul_inv_cancel, subgroupExtendByZero_one,
      subgroupExtendByZero_of_not_mem H π hr]
    simp

include hH hr in
theorem indexTwoInducedOperator_mul (g h : G) :
    indexTwoInducedOperator H π r (g * h) =
      indexTwoInducedOperator H π r g * indexTwoInducedOperator H π r h := by
  have key := subgroupExtendByZero_index_two π hH hr
  ext x : 1
  rw [mul_apply_eq_comp]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · have k₁ := key g h
    have k₂ : ε g * ε (h * r⁻¹) + ε (g * r⁻¹) * ε (r * h * r⁻¹) = ε (g * h * r⁻¹) := by
      simpa only [mul_assoc] using key g (h * r⁻¹)
    rw [indexTwoInducedOperator_apply_zero, indexTwoInducedOperator_apply_zero,
      indexTwoInducedOperator_apply_zero, indexTwoInducedOperator_apply_one, ← k₁, ← k₂]
    simp only [add_apply, mul_apply_eq_comp, map_add]
    abel
  · have k₁ : ε (r * g) * ε h + ε (r * g * r⁻¹) * ε (r * h) = ε (r * (g * h)) := by
      simpa only [mul_assoc] using key (r * g) h
    have k₂ : ε (r * g) * ε (h * r⁻¹) + ε (r * g * r⁻¹) * ε (r * h * r⁻¹) =
        ε (r * (g * h) * r⁻¹) := by
      simpa only [mul_assoc] using key (r * g) (h * r⁻¹)
    rw [indexTwoInducedOperator_apply_one, indexTwoInducedOperator_apply_one,
      indexTwoInducedOperator_apply_zero, indexTwoInducedOperator_apply_one, ← k₁, ← k₂]
    simp only [add_apply, mul_apply_eq_comp, map_add]
    abel

/-- The action of `G` induced from an action of a subgroup `H` of index two, realized on pairs
indexed by the cosets of `1` and of a point `r ∉ H`. -/
def indexTwoInducedAction : G →* (Ψ →L[ℂ] Ψ) where
  toFun := indexTwoInducedOperator H π r
  map_one' := indexTwoInducedOperator_one π hr
  map_mul' := indexTwoInducedOperator_mul π hH hr

theorem indexTwoInducedAction_apply (g : G) :
    indexTwoInducedAction π hH hr g = indexTwoInducedOperator H π r g :=
  rfl

include hr in
private theorem mul_inv_not_mem_of_mem {g : G} (hg : g ∈ H) : g * r⁻¹ ∉ H := fun h =>
  hr (H.inv_mem_iff.mp ((H.mul_mem_cancel_left hg).mp h))

include hr in
private theorem mul_not_mem_of_mem {g : G} (hg : g ∈ H) : r * g ∉ H := fun h =>
  hr ((H.mul_mem_cancel_right hg).mp h)

include hH in
private theorem conj_mem_of_mem {g : G} (hg : g ∈ H) : r * g * r⁻¹ ∈ H :=
  (Subgroup.normal_of_index_eq_two hH).conj_mem g hg r

include hH hr in
private theorem mul_inv_mem_of_not_mem {g : G} (hg : g ∉ H) : g * r⁻¹ ∈ H :=
  (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hg fun h => hr (H.inv_mem_iff.mp h))

include hH hr in
private theorem mul_mem_of_not_mem {g : G} (hg : g ∉ H) : r * g ∈ H :=
  (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hr hg)

include hH in
private theorem conj_not_mem_of_not_mem {g : G} (hg : g ∉ H) : r * g * r⁻¹ ∉ H := fun h => by
  have := (Subgroup.normal_of_index_eq_two hH).conj_mem _ h r⁻¹
  simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
  exact hg this

include hr in
/-- On the subgroup the induced action is diagonal: `g` acts by `π g` on the first coordinate
and by `π (r g r⁻¹)` on the second. -/
theorem indexTwoInducedOperator_of_mem {g : G} (hg : g ∈ H) (x : Ψ) :
    indexTwoInducedOperator H π r g x = ι₀ (ε g (x 0)) + ι₁ (ε (r * g * r⁻¹) (x 1)) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [indexTwoInducedOperator_apply_zero,
      subgroupExtendByZero_of_not_mem H π (mul_inv_not_mem_of_mem hr hg)]
    simp
  · rw [indexTwoInducedOperator_apply_one,
      subgroupExtendByZero_of_not_mem H π (mul_not_mem_of_mem hr hg)]
    simp

include hH in
/-- Outside the subgroup the induced action exchanges the coordinates. -/
theorem indexTwoInducedOperator_of_not_mem {g : G} (hg : g ∉ H) (x : Ψ) :
    indexTwoInducedOperator H π r g x = ι₀ (ε (g * r⁻¹) (x 1)) + ι₁ (ε (r * g) (x 0)) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [indexTwoInducedOperator_apply_zero, subgroupExtendByZero_of_not_mem H π hg]
    simp
  · rw [indexTwoInducedOperator_apply_one,
      subgroupExtendByZero_of_not_mem H π (conj_not_mem_of_not_mem hH hg)]
    simp

include hr in
theorem indexTwoInducedOperator_inclusionZero {g : G} (hg : g ∈ H) (v : E) :
    indexTwoInducedOperator H π r g (ι₀ v) = ι₀ (ε g v) := by
  rw [indexTwoInducedOperator_of_mem π hr hg]
  simp

include hr in
theorem indexTwoInducedOperator_inclusionOne {g : G} (hg : g ∈ H) (v : E) :
    indexTwoInducedOperator H π r g (ι₁ v) = ι₁ (ε (r * g * r⁻¹) v) := by
  rw [indexTwoInducedOperator_of_mem π hr hg]
  simp

include hr in
theorem indexTwoInducedOperator_inv_inclusionZero (v : E) :
    indexTwoInducedOperator H π r r⁻¹ (ι₀ v) = ι₁ v := by
  have hr' : r⁻¹ ∉ H := fun h => hr (H.inv_mem_iff.mp h)
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [indexTwoInducedOperator_apply_zero, subgroupExtendByZero_of_not_mem H π hr']
    simp
  · rw [indexTwoInducedOperator_apply_one, mul_inv_cancel, subgroupExtendByZero_one]
    simp

include hr in
theorem indexTwoInducedOperator_self_apply_zero (x : Ψ) :
    indexTwoInducedOperator H π r r x 0 = x 1 := by
  rw [indexTwoInducedOperator_apply_zero, subgroupExtendByZero_of_not_mem H π hr,
    mul_inv_cancel, subgroupExtendByZero_one]
  simp

end Operator

section Unitary

variable {H} (hH : H.index = 2) {r : G} (hr : r ∉ H)
  (hunit : ∀ (g : H) (x y : E), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)

include hH hr hunit in
/-- The induced action of a unitary action is unitary. -/
theorem inner_indexTwoInducedOperator (g : G) (x y : Ψ) :
    ⟪indexTwoInducedOperator H π r g x, indexTwoInducedOperator H π r g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases hg : g ∈ H
  · rw [indexTwoInducedOperator_apply_zero, indexTwoInducedOperator_apply_zero,
      indexTwoInducedOperator_apply_one, indexTwoInducedOperator_apply_one,
      subgroupExtendByZero_of_not_mem H π (mul_inv_not_mem_of_mem hr hg),
      subgroupExtendByZero_of_not_mem H π (mul_not_mem_of_mem hr hg)]
    simp only [zero_apply, add_zero, zero_add]
    rw [inner_subgroupExtendByZero H π hunit hg,
      inner_subgroupExtendByZero H π hunit (conj_mem_of_mem hH hg)]
  · rw [indexTwoInducedOperator_apply_zero, indexTwoInducedOperator_apply_zero,
      indexTwoInducedOperator_apply_one, indexTwoInducedOperator_apply_one,
      subgroupExtendByZero_of_not_mem H π hg,
      subgroupExtendByZero_of_not_mem H π (conj_not_mem_of_not_mem hH hg)]
    simp only [zero_apply, add_zero, zero_add]
    rw [inner_subgroupExtendByZero H π hunit (mul_inv_mem_of_not_mem hH hr hg),
      inner_subgroupExtendByZero H π hunit (mul_mem_of_not_mem hH hr hg), add_comm]

include hH hr hunit in
theorem norm_indexTwoInducedOperator (g : G) (x : Ψ) :
    ‖indexTwoInducedOperator H π r g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x,
    inner_indexTwoInducedOperator π hH hr hunit]

end Unitary

section Continuity

variable [TopologicalSpace G] [IsTopologicalGroup G]
  {H} (hH : H.index = 2) {r : G} (hr : r ∉ H)

include hH hr in
/-- The induced action of a continuous action of an open subgroup is continuous. -/
theorem isContinuousRepresentation_indexTwoInducedAction (hopen : IsOpen (H : Set G))
    (hπ : IsContinuousRepresentation π) :
    IsContinuousRepresentation (indexTwoInducedAction π hH hr) := by
  have hconj : Continuous fun h : H => (⟨r * h * r⁻¹, conj_mem_of_mem hH h.2⟩ : H) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hsub : Continuous fun p : H × Ψ => indexTwoInducedOperator H π r p.1 p.2 := by
    apply continuous_induced_rng.2
    refine continuous_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have hc : Continuous fun p : H × Ψ => π p.1 (p.2 0) :=
        hπ.comp (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
      refine hc.congr fun p => ?_
      change π p.1 (p.2 0) = indexTwoInducedOperator H π r p.1 p.2 0
      rw [indexTwoInducedOperator_of_mem π hr p.1.2]
      simp [subgroupExtendByZero_of_mem H π p.1.2]
    · have hc : Continuous fun p : H × Ψ =>
          π ⟨r * p.1 * r⁻¹, conj_mem_of_mem hH p.1.2⟩ (p.2 1) :=
        hπ.comp ((hconj.comp continuous_fst).prodMk
          ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
      refine hc.congr fun p => ?_
      change π ⟨r * p.1 * r⁻¹, _⟩ (p.2 1) = indexTwoInducedOperator H π r p.1 p.2 1
      rw [indexTwoInducedOperator_of_mem π hr p.1.2]
      simp [subgroupExtendByZero_of_mem H π (conj_mem_of_mem hH p.1.2)]
  refine continuous_iff_continuousAt.mpr fun q => ?_
  obtain ⟨g₀, x₀⟩ := q
  let φ : H × Ψ → G × Ψ := Prod.map (fun h : H => g₀ * (h : G)) id
  have hφ : IsOpenEmbedding φ :=
    ((Homeomorph.mulLeft g₀).isOpenEmbedding.comp
      hopen.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  have hcomp : Continuous ((fun p : G × Ψ => indexTwoInducedAction π hH hr p.1 p.2) ∘ φ) := by
    have h : ((fun p : G × Ψ => indexTwoInducedAction π hH hr p.1 p.2) ∘ φ) =
        fun p : H × Ψ =>
          indexTwoInducedAction π hH hr g₀ (indexTwoInducedOperator H π r p.1 p.2) := by
      funext p
      simp only [Function.comp_apply, φ, Prod.map_fst, Prod.map_snd, id, map_mul,
        mul_apply_eq_comp]
      rfl
    rw [h]
    exact (indexTwoInducedAction π hH hr g₀).continuous.comp hsub
  have h := hφ.continuousAt_iff.mp (hcomp.continuousAt (x := ((1 : H), x₀)))
  simpa [φ] using h

end Continuity

section Irreducibility

/-- A bounded operator intertwining two operators vanishes if it vanishes on a set of
eigenvectors of the first with dense span whose eigenvalues are not eigenvalues of the
second. -/
theorem eq_zero_of_mul_eq_mul_of_eigenvectors {A T₁ T₂ : E →L[ℂ] E} (hA : A * T₁ = T₂ * A)
    {S : Set E} (hS : Dense (Submodule.span ℂ S : Set E))
    (hS₁ : ∀ v ∈ S, ∃ c : ℂ, T₁ v = c • v ∧ ∀ w, T₂ w = c • w → w = 0) : A = 0 := by
  refine ContinuousLinearMap.ext_on hS fun v hv => ?_
  obtain ⟨c, hc, h₂⟩ := hS₁ v hv
  refine h₂ (A v) ?_
  rw [← mul_apply_eq_comp, ← hA, mul_apply_eq_comp, hc, map_smul]

variable [CompleteSpace E]
  {H} (hH : H.index = 2) {r : G} (hr : r ∉ H)

local notation "ι₀" => indexTwoInclusionZero (E := E)
local notation "ι₁" => indexTwoInclusionOne (E := E)

include hH hr in
/-- Irreducibility of an induced action. If the action `π` of the subgroup is unitary and
irreducible and every bounded operator `A` with `A π(g) = π(r g r⁻¹) A` for all `g ∈ H`
vanishes, the induced action is irreducible. -/
theorem isTopologicallyIrreducible_indexTwoInducedAction
    (hunit : ∀ (g : H) (x y : E), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (hdisj : ∀ A : E →L[ℂ] E, (∀ g : G, g ∈ H → A * ε g = ε (r * g * r⁻¹) * A) → A = 0) :
    IsTopologicallyIrreducible (indexTwoInducedAction π hH hr) := by
  have := hirr.1
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨⟨ι₀ v, 0, fun h => hv (by simpa using congrArg (fun y : Ψ => y 0) h)⟩⟩
  intro S hS hinv
  let R := indexTwoInducedAction π hH hr
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  let P := S.starProjection
  let U (g : G) : Ψ →ₗᵢ[ℂ] Ψ :=
    ⟨(R g).toLinearMap, norm_indexTwoInducedOperator π hH hr hunit g⟩
  have hmap (g : G) : S.map (U g).toLinearMap = S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hinv g y hy
    · intro y hy
      refine ⟨R g⁻¹ y, hinv g⁻¹ y hy, ?_⟩
      change R g (R g⁻¹ y) = y
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
  have hcomm (g : G) (y : Ψ) : P (R g y) = R g (P y) :=
    starProjection_commutes_of_map_eq (U g) S (hmap g) y
  -- the off-diagonal blocks of `P` vanish
  have hA : (p₁).comp (P.comp ι₀) = 0 := by
    refine hdisj _ fun g hg => ?_
    ext v
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [← indexTwoInducedOperator_inclusionZero π hr hg, ← indexTwoInducedAction_apply π hH hr,
      hcomm, indexTwoInducedAction_apply, PiLp.proj_apply, PiLp.proj_apply,
      indexTwoInducedOperator_apply_one,
      subgroupExtendByZero_of_not_mem H π (mul_not_mem_of_mem hr hg), zero_apply, zero_add]
  have hB₀ (g : G) (hg : g ∈ H) :
      (p₀).comp (P.comp ι₁) * ε (r * g * r⁻¹) = ε g * (p₀).comp (P.comp ι₁) := by
    ext v
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [← indexTwoInducedOperator_inclusionOne π hr hg, ← indexTwoInducedAction_apply π hH hr,
      hcomm, indexTwoInducedAction_apply, PiLp.proj_apply, PiLp.proj_apply,
      indexTwoInducedOperator_apply_zero,
      subgroupExtendByZero_of_not_mem H π (mul_inv_not_mem_of_mem hr hg), zero_apply,
      add_zero]
  have hrr : r * r ∈ H := (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false hr hr)
  have hB : (p₀).comp (P.comp ι₁) = 0 := by
    have h0 : (p₀).comp (P.comp ι₁) * ε (r * r) = 0 := by
      refine hdisj _ fun g hg => ?_
      have hg' : r * g * r⁻¹ ∈ H := conj_mem_of_mem hH hg
      have hc : r * (r * g * r⁻¹) * r⁻¹ ∈ H := conj_mem_of_mem hH hg'
      calc (p₀).comp (P.comp ι₁) * ε (r * r) * ε g
          = (p₀).comp (P.comp ι₁) * ε (r * (r * g * r⁻¹) * r⁻¹) * ε (r * r) := by
            rw [mul_assoc, mul_assoc, subgroupExtendByZero_mul_of_mem_left H π hrr,
              subgroupExtendByZero_mul_of_mem_left H π hc]
            congr 2
            group
        _ = ε (r * g * r⁻¹) * (p₀).comp (P.comp ι₁) * ε (r * r) := by
            rw [hB₀ _ hg']
    calc (p₀).comp (P.comp ι₁)
        = (p₀).comp (P.comp ι₁) * ε (r * r) * ε ((r * r)⁻¹) := by
          rw [mul_assoc, subgroupExtendByZero_mul_of_mem_left H π hrr, mul_inv_cancel,
            subgroupExtendByZero_one, mul_one]
      _ = 0 := by rw [h0, zero_mul]
  -- every vector of `S` has its first coordinate in `S`
  have hdiag (y : Ψ) (hy : y ∈ S) : ι₀ (y 0) ∈ S := by
    have h1 : P (ι₀ (y 0)) 1 = 0 := by
      have := congrArg (fun T : E →L[ℂ] E => T (y 0)) hA
      simpa using this
    have hB' : P (ι₁ (y 1)) 0 = 0 := by
      have := congrArg (fun T : E →L[ℂ] E => T (y 1)) hB
      simpa using this
    have hPy : P y = y := Submodule.starProjection_eq_self_iff.mpr hy
    have hsplit : P y 0 = P (ι₀ (y 0)) 0 + P (ι₁ (y 1)) 0 := by
      have h := congrArg (fun z : Ψ => P z 0) (eq_indexTwoInclusionZero_add y)
      simp only [map_add] at h
      exact h
    have h0 : P (ι₀ (y 0)) 0 = y 0 := by
      calc P (ι₀ (y 0)) 0 = P (ι₀ (y 0)) 0 + P (ι₁ (y 1)) 0 := by rw [hB', add_zero]
        _ = P y 0 := hsplit.symm
        _ = y 0 := by rw [hPy]
    refine Submodule.starProjection_eq_self_iff.mp ?_
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [h0]
      simp
    · rw [h1]
      simp
  -- the first coordinates of `S` form a closed invariant subspace for `π`
  let W : Submodule ℂ E := S.comap (ι₀ : E →ₗ[ℂ] Ψ)
  have hWc : IsClosed (W : Set E) := hS.preimage (indexTwoInclusionZero (E := E)).continuous
  have hWinv : ∀ (g : H), ∀ w ∈ W, π g w ∈ W := by
    intro g w hw
    change ι₀ (π g w) ∈ S
    have h := hinv g (ι₀ w) hw
    rw [indexTwoInducedAction_apply, indexTwoInducedOperator_inclusionZero π hr g.2,
      subgroupExtendByZero_of_mem H π g.2] at h
    exact h
  rcases hirr.2 W hWc hWinv with hW | hW
  · left
    refine (Submodule.eq_bot_iff S).mpr fun y hy => ?_
    have hy0 (z : Ψ) (hz : z ∈ S) : z 0 = 0 := by
      have : z 0 ∈ W := hdiag z hz
      rw [hW] at this
      exact (Submodule.mem_bot ℂ).mp this
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [hy0 y hy]
      rfl
    · have h := hy0 (R r y) (hinv r y hy)
      rw [indexTwoInducedAction_apply, indexTwoInducedOperator_self_apply_zero π hr] at h
      rw [h]
      rfl
  · right
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    have h0 (v : E) : ι₀ v ∈ S := by
      have : v ∈ W := by rw [hW]; exact Submodule.mem_top
      exact this
    rw [eq_indexTwoInclusionZero_add y]
    refine S.add_mem (h0 _) ?_
    have h := hinv r⁻¹ (ι₀ (y 1)) (h0 _)
    rwa [indexTwoInducedAction_apply, indexTwoInducedOperator_inv_inclusionZero π hr] at h

end Irreducibility

end Langlands.Archimedean
