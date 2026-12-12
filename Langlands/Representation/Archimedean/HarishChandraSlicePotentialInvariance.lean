import Langlands.Representation.Archimedean.HarishChandraExponentialCartanPotential
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function LieAlgebra Module NormedSpace TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

open private adjoint_mem_fixed from Langlands.Representation.Archimedean.HarishChandraExponentialSliceEquivariance
open private exponentialSliceAdjointCoordinates_one from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceInfinitesimal
open private bilinFormLaplacian_comp_linearEquiv from
  Langlands.Representation.Archimedean.HarishChandraFixedNormTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
private abbrev adjointFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => adjointFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

omit [FiniteDimensional ℝ E] in
private theorem groupTangentConjugation_inv_apply (g : G) (v : E) :
    (groupTangentConjugation I g⁻¹ : E →L[ℝ] E) ((groupTangentConjugation I g : E →L[ℝ] E) v) = v := by
  have h := (groupTangentConjugation_mul I g⁻¹ g).symm
  rw [inv_mul_cancel, groupTangentConjugation_one] at h
  exact DFunLike.congr_fun h v

/-- The adjoint action of an element commuting with the base point,
    restricted to the fixed space. -/
def exponentialSliceFixedAdjointEquiv {a g : G} (hg : Commute g a) : Fixed(a) ≃L[ℝ] Fixed(a) := by
  let K : E →L[ℝ] E := groupTangentConjugation I g
  let L : E →L[ℝ] E := groupTangentConjugation I g⁻¹
  let e : Fixed(a) ≃ₗ[ℝ] Fixed(a) :=
    { toFun := fun v => ⟨K v.val, adjoint_mem_fixed I hg v⟩
      invFun := fun v => ⟨L v.val, adjoint_mem_fixed I hg.inv_left v⟩
      left_inv := fun v => Subtype.ext (groupTangentConjugation_inv_apply I g v.val)
      right_inv := fun v => Subtype.ext (by
        have h := groupTangentConjugation_inv_apply I g⁻¹ v.val
        have he : (groupTangentConjugation I (g⁻¹)⁻¹ : E →L[ℝ] E) = K :=
          congrArg (fun u : G => (groupTangentConjugation I u : E →L[ℝ] E)) (inv_inv g)
        exact (DFunLike.congr_fun he (L v.val)).symm.trans h)
      map_add' := fun u v => Subtype.ext (map_add K u.val v.val)
      map_smul' := fun c v => Subtype.ext (map_smul K c v.val) }
  exact e.toContinuousLinearEquiv

@[simp]
theorem exponentialSliceFixedAdjointEquiv_apply_val {a g : G} (hg : Commute g a) (v : Fixed(a)) :
    (exponentialSliceFixedAdjointEquiv I hg v).val = (groupTangentConjugation I g : E →L[ℝ] E) v.val :=
  rfl

variable [I.Boundaryless] [T2Space G]

omit [I.Boundaryless] [T2Space G] in
private theorem exponentialSliceAdjointCoordinates_zero_fst (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) {g : G} (hg : Commute g a) (y : Fixed(a)) :
    exponentialSliceAdjointCoordinates I a ha g (0, y) = (0, exponentialSliceFixedAdjointEquiv I hg y) := by
  obtain ⟨h₁, h₂⟩ := exponentialSliceAdjointCoordinates_components I a ha hg (0, y)
  exact Prod.ext (Subtype.ext (h₁.trans (map_zero _))) (Subtype.ext h₂)

set_option maxHeartbeats 800000 in
/-- The density potential is invariant under the adjoint action of every
    element commuting with the base point. -/
theorem exponentialSliceDensityPotential_adjoint (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    {g : G} (hg : Commute g a) (y : Fixed(a)) :
    exponentialSliceDensityPotential I hclass a ha L (exponentialSliceFixedAdjointEquiv I hg y) =
      exponentialSliceDensityPotential I hclass a ha L y := by
  let e := exponentialSliceFixedAdjointEquiv I hg
  let δ := fixedExponentialSliceHalfDensity I a L
  let B : LinearMap.BilinForm ℝ Fixed(a) := harishChandraFixedInvariantForm I hclass a
  let hB := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
  let b := finBasis ℝ Fixed(a)
  let c := b.map e.toLinearEquiv
  have hδ : δ ∘ e = δ := by
    funext z
    have h := fixedExponentialSliceDensity_adjointCoordinates I hclass a ha L hg (0, z)
    rw [exponentialSliceAdjointCoordinates_zero_fst I a ha hg z] at h
    exact congrArg Real.sqrt h
  have hpair (u v : Fixed(a)) : B u v = B (e u) (e v) :=
    (harishChandraInvariantForm_apply_adjoint I hclass g (u : E) (v : E)).symm
  have hc (i : Fin (finrank ℝ Fixed(a))) : e (b i) = c i := (b.map_apply e.toLinearEquiv i).symm
  have hLap := bilinFormLaplacian_comp_linearEquiv e B hB c B hB b hpair hc δ y
  rw [hδ, bilinFormLaplacian_basis_independent B hB c b] at hLap
  change bilinFormLaplacian B hB b δ (e y) / δ (e y) = bilinFormLaplacian B hB b δ y / δ y
  exact congrArg₂ HDiv.hDiv hLap.symm (congrFun hδ y)

set_option maxHeartbeats 600000 in
/-- The potential is smooth on any open fixed slice with smooth positive
    density. -/
theorem contDiffOn_exponentialSliceDensityPotential (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    {U : Opens Fixed(a)} (hσ : ContDiffOn ℝ ∞ (fun z : Fixed(a) => fixedExponentialSliceDensity I a L (0, z)) U)
    (hpos : ∀ z : Fixed(a), z ∈ U → 0 < fixedExponentialSliceDensity I a L (0, z)) :
    ContDiffOn ℝ ∞ (exponentialSliceDensityPotential I hclass a ha L) U :=
  contDiffOn_bilinFormLaplacianWeightPotential (E := Fixed(a)) (harishChandraFixedInvariantForm I hclass a)
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha)
    (hσ.sqrt fun z hz => (hpos z hz).ne') (fun z hz => (Real.sqrt_pos.mpr (hpos z hz)).ne')

set_option maxHeartbeats 800000 in
/-- The derivative of the slice potential vanishes in every adjoint orbit
    direction at a point of differentiability. -/
theorem fderiv_exponentialSliceDensityPotential_apply_adjoint (hclass : IsHarishChandraClass (G := G) I)
    (a : G) (ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))) (L : Params(a) ≃L[ℝ] E)
    (X Y : Fixed(a)) (hP : DifferentiableAt ℝ (exponentialSliceDensityPotential I hclass a ha L) Y) :
    fderiv ℝ (exponentialSliceDensityPotential I hclass a ha L) Y (ad ℝ (F(a)) X Y) = 0 := by
  let V := exponentialSliceDensityPotential I hclass a ha L
  let g (t : ℝ) := boundarylessExponential (G := G) I (t • X.val)
  let q (t : ℝ) := (exponentialSliceAdjointCoordinates I a ha (g t) (0, Y)).2
  have hq₀ : q 0 = Y := by
    have hg₀ : g 0 = 1 := by simp [g, boundarylessExponential_zero]
    exact congrArg Prod.snd ((congrArg (fun u : G => exponentialSliceAdjointCoordinates I a ha u (0, Y))
      hg₀).trans (exponentialSliceAdjointCoordinates_one I a ha (0, Y)))
  have hq : HasDerivAt q (ad ℝ (F(a)) X Y) 0 := by
    have h := (ContinuousLinearMap.snd ℝ Orbit(a) Fixed(a)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exponentialSliceAdjointCoordinates I a ha X (0, Y))
    have he := congrArg Prod.snd (exponentialSliceInfinitesimalCoordinates_eq_blocks I a ha X (0, Y))
    change (exponentialSliceInfinitesimalCoordinates I a ha X (0, Y)).2 =
      exponentialSliceFixedAdjointField I a ha X Y at he
    have hv : (exponentialSliceInfinitesimalCoordinates I a ha X (0, Y)).2 = ad ℝ (F(a)) X Y :=
      he.trans (exponentialSliceFixedAdjointField_apply I a ha X Y)
    change HasDerivAt q (exponentialSliceInfinitesimalCoordinates I a ha X (0, Y)).2 0 at h
    rw [← hv]
    exact h
  have hconst : V ∘ q = fun _ : ℝ => V Y := by
    funext t
    let hg : Commute (g t) a := commute_boundarylessExponential_fixed I a X t
    have hq' := congrArg Prod.snd (exponentialSliceAdjointCoordinates_zero_fst I a ha hg Y)
    exact (congrArg V hq').trans (exponentialSliceDensityPotential_adjoint I hclass a ha L hg Y)
  have hder := hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  change HasDerivAt (V ∘ q) (fderiv ℝ V Y (ad ℝ (F(a)) X Y)) 0 at hder
  rw [hconst] at hder
  exact hder.unique (hasDerivAt_const _ _)

end Langlands.Archimedean
