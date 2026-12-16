import Langlands.Global.HermitianNullCoordinates

/-! # Topological coordinates on the null-vector stabilizer -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)
local notation "U" => frameUnitary σ a
local notation "N" => frameNullGroup σ a
local notation "S" => frameSkew σ

local notation "L" => frameLineGroup σ a
local notation "E" => Module.End R V

variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
    {Y : Type} [TopologicalSpace Y]

private local instance : TopologicalSpace E := moduleTopology R E
private local instance : IsModuleTopology R E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing R E

omit [IsTopologicalRing D] in
private theorem continuous_end_of_eval (f : Y → E) (h : ∀ x : V, Continuous fun y => f y x) :
    Continuous f := by
  let b := Free.chooseBasis R V
  let e := b.constr (M' := V) R
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hfun : (fun y => e (fun i => f y (b i))) = f := by
    funext y
    apply b.ext
    intro i
    exact b.constr_basis R _ i
  rw [← hfun]
  exact he.comp (continuous_pi fun i => h (b i))

omit [IsTopologicalRing D] in
/-- Evaluation of the isometry and its inverse detects continuity. -/
theorem continuous_frameUnitary_of_eval (f : Y → U)
    (h : ∀ x : V, Continuous fun y => (f y).val x)
    (hi : ∀ x : V, Continuous fun y => (f y).val.symm x) : Continuous f := by
  apply (isEmbedding_frameUnitaryGL σ a).continuous_iff.mpr
  apply Units.continuous_iff.mpr
  exact ⟨continuous_end_of_eval (R := R) (D := D) _ h,
    continuous_end_of_eval (R := R) (D := D) _ hi⟩

variable (ha : IsUnit a) (hs : σ a = a) (c : R) (hc : c + c = 1)
local notation "u" => frameNullLine σ a ha
local notation "p" => frameNullShift σ a
local notation "q" => frameNullMiddle σ a
local notation "s" => frameNullSkew σ a ha hs c hc

omit [IsTopologicalRing D] in
theorem continuous_frameNullLine : Continuous (u) := by
  have h : Continuous (fun g : N => (u g).val.val) := by
    simp only [frameNullLine_val]
    exact ((continuous_frameUnitary_eval σ a (1,0,0)).comp continuous_subtype_val).fst
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨h,?_⟩
  have hi := h.comp (continuous_inv (G := N))
  simp only [Function.comp_def,map_inv] at hi
  exact hi

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] [IsTopologicalRing D] in
theorem continuous_frameNullShift : Continuous (p) :=
  ((continuous_frameUnitary_eval σ a (0,0,1)).comp continuous_subtype_val).fst

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] [IsTopologicalRing D] in
theorem continuous_frameNullMiddle : Continuous (q) :=
  ((continuous_frameUnitary_eval σ a (0,0,1)).comp continuous_subtype_val).snd.fst

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] in
theorem continuous_frameNullSkew : Continuous (s) := by
  have hσ : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  have hp := continuous_frameNullShift σ a
  have hq := continuous_frameNullMiddle σ a
  exact (hq.add (((hσ.comp hp).mul continuous_const |>.mul hp).const_smul c)).subtype_mk _

private theorem continuous_null_of_columns (f : Y → N)
    (hu : Continuous fun y => u (f y)) (hp : Continuous fun y => p (f y))
    (hq : Continuous fun y => q (f y)) : Continuous f := by
  have hσ : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  have he (l : Y → N) (hl : Continuous fun y => u (l y)) (hm : Continuous fun y => p (l y))
      (hn : Continuous fun y => q (l y)) (x : V) : Continuous fun y => (l y).val.val x := by
    rcases x with ⟨x,b,z⟩
    simp only [fun g => (frameNull_data σ a ha g).apply σ a ha x b z]
    have ht : Continuous fun y => (u (l y)).val.val :=
      Units.continuous_val.comp (continuous_subtype_val.comp hl)
    fun_prop
  apply continuous_induced_rng.mpr
  apply continuous_frameUnitary_of_eval σ a _ (he f hu hp hq)
  have hi : Continuous fun y => u (f y)⁻¹ := by simp only [map_inv]; exact hu.inv
  apply he (fun y => (f y)⁻¹) hi
  · simp only [frameNullShift_inv σ a ha]
    exact ((Units.continuous_val.comp (continuous_subtype_val.comp hi)).mul hp).neg
  · simp only [frameNullMiddle_inv]
    exact hσ.comp hq

/-- The coordinate bijection is a homeomorphism with the product of the
line group, the algebra and the skew subspace. -/
def frameNullHomeomorph (ha : IsUnit a) (hs : σ a = a) (c : R) (hc : c + c = 1) :
    N ≃ₜ (L × D × S) where
  toEquiv := frameNullCoordinates σ a ha hs c hc
  continuous_toFun := (continuous_frameNullLine σ a ha).prodMk
    ((continuous_frameNullShift σ a).prodMk (continuous_frameNullSkew σ a ha hs c hc))
  continuous_invFun := by
    let F := frameNullCoordinates σ a ha hs c hc
    have hu (z : L × D × S) : frameNullLine σ a ha (F.symm z) = z.1 :=
      congrArg Prod.fst (F.apply_symm_apply z)
    have hp (z : L × D × S) : p (F.symm z) = z.2.1 :=
      congrArg (fun w => w.2.1) (F.apply_symm_apply z)
    have hq (z : L × D × S) : q (F.symm z) = z.2.2.val - c • (σ z.2.1 * a * z.2.1) := by
      apply eq_sub_of_add_eq
      rw [← hp z]
      exact congrArg (fun w => w.2.2.val) (F.apply_symm_apply z)
    apply continuous_null_of_columns σ a ha F.symm
    · simp only [hu]; exact continuous_fst
    · simp only [hp]; exact continuous_snd.fst
    · simp only [hq]
      have hσ : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
      fun_prop

variable [T2Space D]

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] in
theorem isClosed_frameLineGroup : IsClosed (L : Set Dˣ) := by
  have hσ : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  exact isClosed_eq (((hσ.comp Units.continuous_val).mul continuous_const).mul
    Units.continuous_val) continuous_const

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] in
theorem isClosed_frameSkew : IsClosed (S : Set D) := by
  have hσ : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  exact isClosed_eq hσ continuous_id.neg

omit [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D] [IsTopologicalRing D] in
theorem isClosed_frameNullGroup : IsClosed (N : Set U) :=
  isClosed_eq (continuous_frameUnitary_eval σ a (0,1,0)) continuous_const

end Langlands.Global.WeilSiegel
