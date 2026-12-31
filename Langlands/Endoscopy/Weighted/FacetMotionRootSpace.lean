import Langlands.Endoscopy.Weighted.FacetMotionProjection
import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # Subgroup stability of sums of ambient root spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.MotionIntegral

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable SubsystemMotion
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I}
    {k : Type r} [Field k] [Finite k] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k}
    {N : ℕ} {W : Words I} {h : R ⊆ R₀} {j : C.G ⟶ C₀.G}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
attribute [local instance] rootsFinite

/-- Span of the specified root lines in a chart, defined by its coordinates. -/
def rootSpace (C : Chart R P) (U : Set R) : Submodule K (Additive (lieKernel C.G K)) where
  carrier := {X | (C.expand.symm X).1 = 0 ∧ ∀ a ∉ U, (C.expand.symm X).2 a = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx, h⟩ ⟨hy, k⟩
    simp only [Set.mem_ofPred_eq, map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      hx, hy, add_zero, true_and]
    intro a ha
    rw [h a ha, k a ha, add_zero]
  smul_mem' := by
    rintro z X ⟨hx, h⟩
    simp only [Set.mem_ofPred_eq, map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      hx, smul_zero, true_and]
    intro a ha
    rw [h a ha, smul_zero]

theorem mem_rootSpace {U : Set R} {X : Additive (lieKernel C.G K)} :
    X ∈ rootSpace C U ↔ (C.expand.symm X).1 = 0 ∧ ∀ a ∉ U, (C.expand.symm X).2 a = 0 := Iff.rfl

theorem root_mem (C : Chart R P) {U : Set R} {a : R} (ha : a ∈ U) : C.root a ∈ rootSpace C U := by
  classical
  rw [mem_rootSpace, Denominator.expand_symm_root]
  exact ⟨rfl, fun b hb => Pi.single_eq_of_ne (show b ≠ a from fun h => hb (h.symm ▸ ha)) _⟩

theorem root_sum {U : Set R} {X : Additive (lieKernel C.G K)} (hx : X ∈ rootSpace C U) :
    X = ∑ a, (C.expand.symm X).2 a • C.root a := by
  have he := decompose C X
  rw [(mem_rootSpace.mp hx).1, show ((0 : ToralPoint D K), (0 : R → K)) = 0 from rfl,
    map_zero, zero_add] at he
  exact he

/-- The selected roots are disjoint from the subgroup and closed under
addition of a subgroup root whenever that sum is an ambient root. -/
structure ClosedRoots (h : R ⊆ R₀) (U : Set R₀) : Prop where
  disjoint (a : R) : Set.inclusion h a ∉ U
  add (a : R) {b c : R₀} : b ∈ U → D.datum.root c = D.datum.root a + D.datum.root b → c ∈ U

namespace ClosedRoots

variable {U : Set R₀} (hu : ClosedRoots h U) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hn : C₀.NormalizedBy W) (hj : C₀.Restricts C h j)

include hu hj in
theorem disjoint_map {Y : Additive (lieKernel C.G K)}
    (hy : Lie.targetMapLinear j K Y ∈ rootSpace C₀ U) : Y = 0 := by
  rw [mem_rootSpace, hj.expand_symm] at hy
  apply C.expand.symm.injective
  rw [map_zero]
  refine Prod.ext hy.1 ?_
  funext a
  have he := hy.2 (Set.inclusion h a) (hu.disjoint a)
  simpa [insertRoots, Set.inclusion, a.property] using he

include hu hp hr hn hj

private theorem lie_root (a : R) {b : R₀} (hb : b ∈ U) :
    ⁅Lie.targetMapLinear j K (C.root a), C₀.root b⁆ ∈ rootSpace C₀ U := by
  rw [hj.map_root]
  have hne : D.datum.root b ≠ -D.datum.root (Set.inclusion h a) := by
    intro he
    obtain ⟨a', ha'⟩ := C.exists_neg_root a
    have e : b = Set.inclusion h a' := Subtype.ext (D.datum.root.injective (he.trans ha'.symm))
    exact hu.disjoint a' (e ▸ hb)
  by_cases hs : ∃ c : R₀, D.datum.root c = D.datum.root (Set.inclusion h a) + D.datum.root b
  · obtain ⟨c, hc⟩ := hs
    obtain ⟨z, -, he⟩ := unit_triple hp hr hn hc
    rw [he]
    exact (rootSpace C₀ U).smul_mem z (root_mem C₀ (hu.add a hb hc))
  · rw [bracket_zero C₀ _ _ hne hs]
    exact Submodule.zero_mem _

theorem lie (Y : Additive (lieKernel C.G K)) {X : Additive (lieKernel C₀.G K)}
    (hx : X ∈ rootSpace C₀ U) : ⁅Lie.targetMapLinear j K Y, X⁆ ∈ rootSpace C₀ U := by
  rw [root_sum hx, lie_sum]
  apply Submodule.sum_mem
  intro b _
  by_cases hb : b ∈ U
  · rw [lie_smul]
    apply Submodule.smul_mem
    rw [decompose C Y, map_add, map_sum, add_lie, hj.map_toral, toral_root, sum_lie]
    apply Submodule.add_mem _ ((rootSpace C₀ U).smul_mem _ (root_mem C₀ hb))
    apply Submodule.sum_mem
    intro a _
    rw [map_smul, smul_lie]
    exact (rootSpace C₀ U).smul_mem _ (hu.lie_root hp hr hn hj a hb)
  · rw [(mem_rootSpace.mp hx).2 b hb, zero_smul, lie_zero]
    exact Submodule.zero_mem _

/-- The translate is stable under the coroots because the conjugated
coroots still lie in the subgroup Lie algebra. -/
theorem stable_translate (g : GeometricLie.Points K C.G) :
    CorootStable C₀ (fun X => act j g X ∈ rootSpace C₀ U) where
  zero := by rw [map_zero]; exact Submodule.zero_mem _
  add hx hy := by rw [map_add]; exact Submodule.add_mem _ hx hy
  scale z {X} _ hx := by rw [map_smul]; exact Submodule.smul_mem _ _ hx
  coroot a {X} hx := by
    rw [act_apply, Lie.adjoint_lie, ← hj.map_toral, ← SplitExistence.targetMapLinear_adjoint]
    exact hu.lie hp hr hn hj _ hx

omit hu hp hr hn hj in
private theorem project_act {a : R₀} (ha : a ∈ U) (g : GeometricLie.Points K C.G) :
    act j g⁻¹ (act j g (C₀.root a)) ∈ rootSpace C₀ U := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  exact root_mem C₀ ha

/-- The ambient torus component of the image vanishes by disjointness. -/
private theorem toral_zero {a : R₀} (ha : a ∈ U) (g : GeometricLie.Points K C.G) :
    (C₀.expand.symm (act j g (C₀.root a))).1 = 0 := by
  have he := (hu.stable_translate hp hr hn hj g⁻¹).toral hp hr (project_act (C := C) (C₀ := C₀) (j := j) ha g)
  rw [← hj.map_toral, act_map (C := C) (C₀ := C₀)] at he
  have hz := hu.disjoint_map hj he
  apply_fun adjoint C.G K g at hz
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    map_zero] at hz
  exact congrArg Prod.fst (C.expand.map_eq_zero_iff.mp hz)

/-- The chosen sum of root spaces is preserved by the geometric group. -/
theorem act_root {a : R₀} (ha : a ∈ U) (g : GeometricLie.Points K C.G) :
    act j g (C₀.root a) ∈ rootSpace C₀ U := by
  refine mem_rootSpace.mpr ⟨hu.toral_zero hp hr hn hj ha g, fun b hb => ?_⟩
  refine zero_of_product (C := C) (C₀ := C₀) j a b ?_ g
  intro y
  have he := (hu.stable_translate hp hr hn hj y⁻¹).project hp hr
    (project_act (C := C) (C₀ := C₀) (j := j) ha y) b
  have hzero := (mem_rootSpace.mp he).2 b hb
  rwa [map_smul, map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at hzero

end ClosedRoots
end Langlands.Endoscopy.Weighted.Facet.MotionIntegral
