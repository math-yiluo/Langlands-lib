import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Batteries.Tactic.OpenPrivate

/-! # Vector space charts for a boundaryless Lie group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function Set
open scoped Manifold ContDiff Topology

namespace Langlands.Geometry.Manifold

open private bracket_eq_fderiv_leftPartial from Langlands.Geometry.Manifold.GroupAdjointDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

local notation "J" => 𝓘(ℝ, E)

private def vectorChart (x : G) : OpenPartialHomeomorph G E where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

variable (G) in
/-- Use the extended charts of the boundaryless model as the preferred charts
and as the atlas, with the vector space itself as model space. -/
@[instance_reducible] def boundarylessVectorCharts : ChartedSpace E G where
  atlas := range (vectorChart I)
  chartAt := vectorChart I
  mem_chart_source := mem_extChartAt_source
  chart_mem_atlas := fun x => ⟨x, rfl⟩

variable (G) in
theorem isManifold_boundarylessVectorCharts [IsManifold I ∞ G] :
    letI := boundarylessVectorCharts I G
    IsManifold J ∞ G := by
  let := boundarylessVectorCharts I G
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact (contDiffOn_ext_coord_change (I := I) (n := ∞) y x).mono fun _ hz => hz.1

/-- A smooth complex-valued function remains smooth in the vector space charts. -/
theorem contMDiff_boundarylessVectorCharts {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    letI := boundarylessVectorCharts I G
    ContMDiff J 𝓘(ℝ, ℂ) ∞ f := by
  let := boundarylessVectorCharts I G
  intro x
  have h := contMDiffAt_iff.mp (hf x)
  rw [I.range_eq_univ] at h
  rw [contMDiffAt_iff, (J).range_eq_univ]
  exact h

variable [Group G] [LieGroup I ∞ G]

variable (G) in
/-- Smooth multiplication and inversion in the vector space charts. -/
theorem lieGroup_boundarylessVectorCharts :
    letI := boundarylessVectorCharts I G
    LieGroup J ∞ G := by
  let := boundarylessVectorCharts I G
  let : IsManifold J ∞ G := isManifold_boundarylessVectorCharts I G
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · intro p
    have h := contMDiffAt_iff.mp (contMDiff_mul (G := G) I ∞ p)
    rw [(I.prod I).range_eq_univ] at h
    rw [contMDiffAt_iff, ((J).prod J).range_eq_univ]
    exact h
  · intro x
    have h := contMDiffAt_iff.mp (contMDiff_inv (G := G) I ∞ x)
    rw [I.range_eq_univ] at h
    rw [contMDiffAt_iff, (J).range_eq_univ]
    exact h

/-- The tangent conjugation operators in the two models agree on `E`. -/
theorem groupTangentConjugation_boundarylessVectorCharts (g : G) :
    letI := boundarylessVectorCharts I G
    letI := lieGroup_boundarylessVectorCharts I G
    (groupTangentConjugation J g : E →L[ℝ] E) = (groupTangentConjugation I g : E →L[ℝ] E) := by
  let := boundarylessVectorCharts I G
  let := lieGroup_boundarylessVectorCharts I G
  have hi : ContMDiff I I ∞ (fun x : G => g * x * g⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hj : ContMDiff J J ∞ (fun x : G => g * x * g⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  unfold groupTangentConjugation mfderiv
  rw [ite_eq_left (hj.mdifferentiable (by simp) 1), ite_eq_left (hi.mdifferentiable (by simp) 1), (J).range_eq_univ, I.range_eq_univ]
  rfl

variable [CompleteSpace E]
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable (G) in
/-- The tangent Lie bracket as an operation on the vector space of the model. -/
def modelLieBracket : E → E → E := @Bracket.bracket (GroupLieAlgebra I G) (GroupLieAlgebra I G) _

/-- With both tangent spaces identified with `E`, the brackets coincide. -/
theorem bracket_boundarylessVectorCharts (X Y : E) :
    letI := boundarylessVectorCharts I G
    letI := lieGroup_boundarylessVectorCharts I G
    letI : LieGroup J (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    modelLieBracket J G X Y = modelLieBracket I G X Y := by
  let := boundarylessVectorCharts I G
  let := lieGroup_boundarylessVectorCharts I G
  let : LieGroup J (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact (bracket_eq_fderiv_leftPartial J (G := G) X Y).trans
    (bracket_eq_fderiv_leftPartial I (G := G) X Y).symm

end Langlands.Geometry.Manifold
