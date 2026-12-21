import Langlands.Endoscopy.Archimedean.PaleyWienerEstimate
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The locally convex Paley–Wiener spaces of MW IV.1.3 -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- Radii of exponential type. -/
abbrev Radius := ↥(Set.Ioi (0 : ℝ))

theorem weight_nonneg {n : ℕ} (r : ℝ) (d : ℝ≥0) (N : ℕ) (w : Parameter n) :
    0 ≤ weight r d N w := by unfold weight; positivity

theorem weight_anti {n : ℕ} {r s : ℝ} (h : r ≤ s) (d : ℝ≥0) (N : ℕ) (w : Parameter n) :
    weight s d N w ≤ weight r d N w := by
  unfold weight
  gcongr

namespace Data

variable {E : Type*} (P : Data E)

/-- The vector subspace at a fixed radius. -/
def stage (r : Radius) : Submodule ℂ P.Family where
  carrier := {f | P.Full r f}
  zero_mem' := by
    refine ⟨fun e => differentiable_const _, fun N => ⟨0, le_rfl, ?_⟩⟩
    intro e w
    simp
  add_mem' {f g} hf hg := by
    refine ⟨fun e => (hf.1 e).add (hg.1 e), fun N => ?_⟩
    obtain ⟨A, ha, hA⟩ := hf.2 N
    obtain ⟨B, hb, hB⟩ := hg.2 N
    refine ⟨A+B, add_nonneg ha hb, fun e w => ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le (f e w) (g e w))
      (weight_nonneg _ _ _ _)) ?_
    rw [mul_add]
    exact add_le_add (hA e w) (hB e w)
  smul_mem' c f hf := by
    refine ⟨fun e => (hf.1 e).const_smul c, fun N => ?_⟩
    obtain ⟨A, ha, hA⟩ := hf.2 N
    refine ⟨‖c‖ * A, by positivity, fun e w => ?_⟩
    simp only [Pi.smul_apply, norm_smul, mul_left_comm (weight _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hA e w) (norm_nonneg _)

theorem stage_mono {r s : Radius} (h : r ≤ s) : P.stage r ≤ P.stage s := by
  intro f hf
  refine ⟨hf.1, fun N => ?_⟩
  obtain ⟨A, ha, hA⟩ := hf.2 N
  exact ⟨A, ha, fun e w => le_trans
    (mul_le_mul_of_nonneg_right (weight_anti h _ _ _) (norm_nonneg _)) (hA e w)⟩

/-- Type with its own topology, independent of the pointwise topology on families. -/
def Stage (r : Radius) := ↥(P.stage r)
  deriving AddCommGroup, Module ℝ, Module ℂ

instance (r : Radius) : IsScalarTower ℝ ℂ (P.Stage r) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ↥(P.stage r))

/-- Underlying entire family at a fixed radius. -/
def readStage (r : Radius) : P.Stage r →ₗ[ℂ] P.Family := (P.stage r).subtype

theorem readStage_full {r : Radius} (f : P.Stage r) : P.Full r (P.readStage r f) :=
  (show ↥(P.stage r) from f).property

/-- Disjoint union of complexified duals. -/
abbrev Point := Σ e, Parameter (P.dim e)

/-- The imaginary duals. -/
def axis : Set P.Point := {x | realPart x.2 = 0}

/-- Weighted absolute evaluation. -/
def pointSeminorm (r : Radius) (N : ℕ) (x : P.Point) : Seminorm ℂ (P.Stage r) :=
  (show ℝ≥0 from ⟨weight r (P.size x.1) N x.2, weight_nonneg _ _ _ _⟩) •
    (normSeminorm ℂ ℂ).comp (show P.Stage r →ₗ[ℂ] ℂ from
      { toFun := fun f => P.readStage r f x.1 x.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

theorem pointSeminorm_apply (r : Radius) (N : ℕ) (x : P.Point) (f : P.Stage r) :
    P.pointSeminorm r N x f = weight r (P.size x.1) N x.2 * ‖P.readStage r f x.1 x.2‖ := rfl

theorem bounded_pointSeminorm (r : Radius) (S : Set P.Point) (N : ℕ) :
    BddAbove (Set.range (fun x : S => P.pointSeminorm r N x)) := by
  rw [Seminorm.bddAbove_range_iff]
  intro f
  obtain ⟨A, _, hA⟩ := (P.readStage_full f).2 N
  exact ⟨A, by rintro _ ⟨x, rfl⟩; exact hA x.val.1 x.val.2⟩

/-- Take `S = Set.univ` for the full seminorms and `S = P.axis` for the imaginary ones. -/
def seminorms (r : Radius) (S : Set P.Point) : SeminormFamily ℂ (P.Stage r) ℕ :=
  fun N => ⨆ x : S, P.pointSeminorm r N x

theorem point_le (r : Radius) (S : Set P.Point) (N : ℕ) (x : P.Point) (hx : x ∈ S)
    (f : P.Stage r) : P.pointSeminorm r N x f ≤ P.seminorms r S N f :=
  (le_ciSup (P.bounded_pointSeminorm r S N) (⟨x,hx⟩ : S) :
    P.pointSeminorm r N x ≤ P.seminorms r S N) f

theorem seminorm_le (r : Radius) (S : Set P.Point) (N : ℕ) (f : P.Stage r)
    {A : ℝ} (ha : 0 ≤ A) (hA : ∀ x ∈ S, P.pointSeminorm r N x f ≤ A) :
    P.seminorms r S N f ≤ A := by
  unfold seminorms
  rw [Seminorm.iSup_apply (P.bounded_pointSeminorm r S N)]
  exact Real.iSup_le (fun x => hA x x.property) ha

instance stageTopology (r : Radius) : TopologicalSpace (P.Stage r) :=
  (P.seminorms r Set.univ).moduleFilterBasis.topology

theorem withSeminorms (r : Radius) : WithSeminorms (P.seminorms r Set.univ) := ⟨rfl⟩

instance (r : Radius) : IsTopologicalAddGroup (P.Stage r) := (P.withSeminorms r).isTopologicalAddGroup
instance (r : Radius) : ContinuousSMul ℂ (P.Stage r) := (P.withSeminorms r).continuousSMul
instance (r : Radius) : LocallyConvexSpace ℝ (P.Stage r) := (P.withSeminorms r).toLocallyConvexSpace

/-- The union over radii, as a subspace of all families. -/
def space : Submodule ℂ P.Family where
  carrier := {f | ∃ r : Radius, f ∈ P.stage r}
  zero_mem' := ⟨⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩, Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨r, hf⟩ ⟨s, hg⟩
    exact ⟨max r s, Submodule.add_mem _ (P.stage_mono (le_max_left _ _) hf)
      (P.stage_mono (le_max_right _ _) hg)⟩
  smul_mem' := by
    rintro c f ⟨r, hf⟩
    exact ⟨r, Submodule.smul_mem _ c hf⟩

/-- The Paley–Wiener space with the locally convex inductive limit topology. -/
def Space := ↥P.space
  deriving AddCommGroup, Module ℝ, Module ℂ

instance : IsScalarTower ℝ ℂ P.Space := inferInstanceAs (IsScalarTower ℝ ℂ ↥P.space)

/-- Underlying family of a Paley–Wiener function. -/
def read : P.Space →ₗ[ℂ] P.Family := P.space.subtype

/-- Inclusion into the inductive limit. -/
def incl (r : Radius) : P.Stage r →ₗ[ℂ] P.Space :=
  Submodule.inclusion (show P.stage r ≤ P.space from fun f h => show ∃ s, f ∈ P.stage s from ⟨r,h⟩)

/-- Finest locally convex complex vector topology making all inclusions continuous. -/
@[instance_reducible] def limitTopology (S : Set P.Point) : TopologicalSpace P.Space :=
  sInf {t : TopologicalSpace P.Space |
    (∀ r, @Continuous _ _ (P.seminorms r S).moduleFilterBasis.topology t (P.incl r)) ∧
    @IsTopologicalAddGroup P.Space t _ ∧ @ContinuousSMul ℂ P.Space _ _ t ∧
    @LocallyConvexSpace ℝ P.Space _ _ _ _ t}

instance spaceTopology : TopologicalSpace P.Space := P.limitTopology Set.univ

instance : IsTopologicalAddGroup P.Space :=
  isTopologicalAddGroup_sInf fun _ ⟨_, ht, _, _⟩ => ht
instance : ContinuousSMul ℂ P.Space := continuousSMul_sInf fun _ ⟨_, _, ht, _⟩ => ht
instance : LocallyConvexSpace ℝ P.Space := .sInf fun _ ⟨_, _, _, ht⟩ => ht

/-- Increase the radius without changing the family. -/
def enlarge {r s : Radius} (h : r ≤ s) : P.Stage r →ₗ[ℂ] P.Stage s :=
  Submodule.inclusion (P.stage_mono h)

theorem continuous_enlarge {r s : Radius} (h : r ≤ s) : Continuous (P.enlarge h) := by
  apply WithSeminorms.continuous_of_isBounded (P.withSeminorms r) (P.withSeminorms s)
  intro N
  refine ⟨{N}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]
  intro f
  apply P.seminorm_le s Set.univ N (P.enlarge h f) (apply_nonneg _ _)
  intro x hx
  refine le_trans ?_ (P.point_le r Set.univ N x hx f)
  rw [pointSeminorm_apply, pointSeminorm_apply]
  exact mul_le_mul_of_nonneg_right (weight_anti h _ _ _) (norm_nonneg _)

theorem continuous_incl (r : Radius) : Continuous (P.incl r) := by
  rw [continuous_iff_coinduced_le]
  apply le_sInf
  intro t ht
  rw [← continuous_iff_coinduced_le]
  exact ht.1 r

/-- Universal property of the locally convex inductive limit. -/
theorem continuous_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [t : TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V] (L : P.Space →ₗ[ℂ] V) :
    Continuous L ↔ ∀ r, Continuous (L ∘ P.incl r) := by
  refine ⟨fun hc r => hc.comp (P.continuous_incl r), fun hc => ?_⟩
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, isTopologicalAddGroup_induced L, continuousSMul_induced L,
    LocallyConvexSpace.induced (L.restrictScalars ℝ)⟩
  exact fun r => continuous_induced_rng.2 (hc r)

/-- Evaluation at a prescribed point on a prescribed slice. -/
def eval (e : E) (w : Parameter (P.dim e)) : P.Space →L[ℂ] ℂ := by
  let L : P.Space →ₗ[ℂ] ℂ :=
    { toFun := fun f => P.read f e w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L, (P.continuous_iff L).2 fun r => ?_⟩
  apply WithSeminorms.continuous_normedSpace_rng ℂ (P.withSeminorms r) (L.comp (P.incl r))
  let c : ℝ≥0 := ⟨Real.exp (r * ‖realPart w‖), by positivity⟩
  refine ⟨{0}, c, ?_⟩
  rw [Finset.sup_singleton]
  intro f
  have h := P.point_le r Set.univ 0 ⟨e,w⟩ (Set.mem_univ _) f
  change ‖P.readStage r f e w‖ ≤ Real.exp (r * ‖realPart w‖) * P.seminorms r Set.univ 0 f
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [pointSeminorm_apply, weight, pow_zero, one_mul, ← mul_assoc, ← Real.exp_add]
  simp

end Data

/-- The two formulations agree at each radius and on the locally convex inductive limit. -/
def PaleyWienerComparisonStatement : Prop :=
  ∀ (E : Type*) (P : Data E),
    (∀ (r : Radius) (f : P.Family), P.Full r f ↔ P.OnAxis r f) ∧
    (∀ r, P.seminorms r Set.univ = P.seminorms r P.axis) ∧
    P.limitTopology Set.univ = P.limitTopology P.axis

end Langlands.Endoscopy.Archimedean.PW
