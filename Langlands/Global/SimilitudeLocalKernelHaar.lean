import Langlands.Shimura.Unitary.SimilitudeLocalExponentialHaar

/-! # Haar measure in a finite-place similitude kernel chart -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Set Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance] LieRing.ofAssociativeRing

variable {F A T : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
  [IsUltrametricDist A] [Group T] (σ : AlgebraInvolution F A) (f : σ.similitudes →* T)
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

/-- The norm congruence subgroup of the kernel of a local similitude homomorphism. -/
def normSimilitudeKernelCongruence : OpenSubgroup f.ker where
  toSubgroup := (σ.normSimilitudeCongruence hr.le hr₁).subgroupOf f.ker
  isOpen' := (σ.isOpen_normSimilitudeCongruence hr hr₁).preimage continuous_subtype_val

local notation "L" => σ.similitudeLieAlgebra
local notation "D" => closedBall (0 : L) r
local notation "C" => σ.normSimilitudeCongruence hr.le hr₁
local notation "J" => normSimilitudeKernelCongruence σ f hr hr₁

variable {P : Submodule F A}

private def lieBallSubtypeHomeomorph (hP : P ≤ σ.similitudeLieAlgebra.toSubmodule) :
    closedBall (0 : P) r ≃ₜ {x : D // (x.val : A) ∈ P} where
  toFun x := ⟨⟨Submodule.inclusion hP x.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨(x.val.val : A), x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val (p := (· ∈ P : A → Prop))).comp
    continuous_subtype_val).subtype_mk _ |>.subtype_mk _ |>.subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
    continuous_subtype_val)).subtype_mk _ |>.subtype_mk _

private def congruenceKernelSubtypeHomeomorph :
    {g : C // f g.val = 1} ≃ₜ J where
  toFun g := ⟨⟨g.val.val, MonoidHom.mem_ker.mpr g.property⟩, g.val.property⟩
  invFun g := ⟨⟨g.val.val, g.property⟩, MonoidHom.mem_ker.mp g.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A criterion for membership in the kernel restricts the similitude chart
to a chart of the kernel congruence subgroup. -/
def normSimilitudeKernelChart (hP : P ≤ σ.similitudeLieAlgebra.toSubmodule) (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) :
    closedBall (0 : P) r ≃ₜ J :=
  Homeomorph.trans (lieBallSubtypeHomeomorph σ (r := r) hP)
    (Homeomorph.trans (Homeomorph.subtype e fun x => (hker x).symm)
      (congruenceKernelSubtypeHomeomorph σ f hr hr₁))

private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩
private local instance : MeasurableSpace J := borel J
private local instance : BorelSpace J := ⟨rfl⟩

/-- Additive Haar on the kernel Lie ball, transported through the restricted chart. -/
def normSimilitudeKernelHaarInChart (hP : P ≤ σ.similitudeLieAlgebra.toSubmodule) (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) (μ : Measure P) :
    Measure J :=
  (μ.comap (Subtype.val : closedBall (0 : P) r → P)).map
    (σ.normSimilitudeKernelChart f hr hr₁ hP e hker)

variable [ProperSpace P]

/-- The transported kernel chart measure is Haar when the original chart
preserves distances to the underlying units. -/
theorem isHaarMeasure_normSimilitudeKernelHaarInChart
    (hP : P ≤ σ.similitudeLieAlgebra.toSubmodule) (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P)
    (hDist : ∀ x y, dist (σ.underlyingUnit (e x).val : A) (σ.underlyingUnit (e y).val : A) =
      dist x y) (μ : Measure P) [μ.IsAddHaarMeasure] :
    (σ.normSimilitudeKernelHaarInChart f hr hr₁ hP e hker μ).IsHaarMeasure := by
  let u := σ.underlyingUnit.comp (f.ker.subtype.comp (J).toSubgroup.subtype)
  let : IsUltrametricDist P := IsUltrametricDist.subtype (· ∈ P)
  let : IsTopologicalGroup J := inferInstanceAs (IsTopologicalGroup (J).toSubgroup)
  refine isHaarMeasure_map_comap_closedBall_of_normCongruence (H := J) hr
    (σ.normSimilitudeKernelChart f hr hr₁ hP e hker) u
    (fun k => ?_) (fun x y => ?_) μ
  · exact (show ‖(u k : A) - 1‖ ≤ r from k.property).trans_lt hr₁
  · exact hDist ⟨Submodule.inclusion hP x.val, x.property⟩
      ⟨Submodule.inclusion hP y.val, y.property⟩

end Langlands.Shimura.AlgebraInvolution
