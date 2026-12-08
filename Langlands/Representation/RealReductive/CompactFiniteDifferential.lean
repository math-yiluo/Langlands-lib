import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Representation.Archimedean.LieGroupCompactFiniteSmoothness
import Langlands.Representation.Archimedean.ManifoldSmoothVectorEnvelopingAction
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.Representation

/-!
# Differentiation on compact-finite vectors

The smooth-vector Lie action of an admissible Hilbert representation preserves
the vectors finite under the Cartan fixed subgroup.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean Langlands.Geometry.Manifold
open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "K" => R.maximalCompact
local notation "F" => (continuousFinite (π.action.comp (K).subtype)).toSubmodule
local notation "S" => Archimedean.smoothVectors I π.action

/-- In an admissible Hilbert representation the vectors finite under the
Cartan fixed subgroup are smooth for the exponential charts. -/
theorem compactFinite_le_smoothVectors (hadm : Archimedean.IsAdmissible π.action K) : F ≤ S := by
  let : T2Space G := R.isEmbedding.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let ν := Measure.haarMeasure (⊤ : PositiveCompacts K)
  let : IsProbabilityMeasure ν :=
    ⟨by simpa only [PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))⟩
  intro v hv
  exact isSmoothVector_of_normCompactFinite_lieGroup (Measure.haar : Measure G)
    π.action π.continuous_action K ν hadm v hv

private theorem action_lieDerivative (g : G) (X : R.lieAlgebra)
    {v : π.Space} (hv : Archimedean.IsSmoothVector I π.action v) :
    π.action g (lieDerivative I π.action X v) =
      lieDerivative I π.action (R.adjoint g X) (π.action g v) := by
  let A := (π.action g).restrictScalars ℝ
  let f := orbitMap π.action v
  let f' := orbitMap π.action (π.action g v)
  let c : G → G := fun a => g * a * g⁻¹
  have h : (A ∘ f) = f' ∘ c := by
    funext a
    change (π.action g * π.action a) v = (π.action (g * a * g⁻¹) * π.action g) v
    rw [← map_mul, ← map_mul, mul_assoc (g * a), inv_mul_cancel, mul_one]
  have hf : MDifferentiableAt I 𝓘(ℝ, π.Space) f 1 := hv.mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt I 𝓘(ℝ, π.Space) f' (c 1) :=
    (Archimedean.isSmoothVector_apply I π.action hv g).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I I c 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
      ContMDiff I I ∞ c).mdifferentiableAt (by simp)
  have hd := congrArg (fun m : G → π.Space => mfderiv I 𝓘(ℝ, π.Space) m 1 X) h
  rw [mfderiv_comp 1 A.differentiableAt.mdifferentiableAt hf,
    ContinuousLinearMap.mfderiv_eq, mfderiv_comp 1 hf' hc] at hd
  let D : G → R.lieAlgebra →L[ℝ] π.Space := fun a => mfderiv I 𝓘(ℝ, π.Space) f' a
  change π.action g (lieDerivative I π.action X v) =
    D (c 1) (groupTangentConjugation I g X) at hd
  have hc₁ : c 1 = 1 := by simp [c]
  change π.action g (lieDerivative I π.action X v) = D 1 (R.adjoint g X)
  simpa only [hc₁, R.groupTangentConjugation_eq_adjoint] using hd

private abbrev smoothLieAction : R.lieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ S :=
  (SmoothVectorManifold.lieAction I π.action).comp R.expChartLieEquiv.toLieHom

private theorem lieDerivative_mem_compactFinite (hadm : Archimedean.IsAdmissible π.action K)
    (X : R.lieAlgebra) (v : F) : lieDerivative I π.action X v.val ∈ F := by
  let j : F →ₗ[ℂ] S := Submodule.inclusion (R.compactFinite_le_smoothVectors π hadm)
  let W := finiteOrbitSpan v
  let : FiniteDimensional ℂ W := isFiniteVector_continuousFinite v
  let b := Module.finBasis ℝ R.lieAlgebra
  let D := smoothLieAction R π
  let f (i : Fin (Module.finrank ℝ R.lieAlgebra)) : W →ₗ[ℂ] π.Space :=
    (S).subtype.comp ((D (b i)).comp (j.comp W.subtype))
  let T : Submodule ℂ π.Space := ⨆ i, LinearMap.range (f i)
  let : FiniteDimensional ℂ T := by dsimp only [T]; infer_instance
  change FiniteVectors.IsFiniteVector (normCompactRepresentation K π.action) _
  apply Submodule.finiteDimensional_of_le (S₂ := T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let w : W := finiteOrbitCurve v k
  have hv : Archimedean.IsSmoothVector I π.action v.val := (j v).property
  change π.action k.val (lieDerivative I π.action X v.val) ∈ T
  rw [R.action_lieDerivative π k.val X hv]
  change (D (R.adjoint k.val X) (j w.val) : π.Space) ∈ T
  have h := congrArg (fun Y : R.lieAlgebra => (D Y (j w.val) : π.Space))
    (b.sum_repr (R.adjoint k.val X))
  change (D (∑ i, b.repr (R.adjoint k.val X) i • b i) (j w.val) : π.Space) =
    (D (R.adjoint k.val X) (j w.val) : π.Space) at h
  rw [← h, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum]
  apply T.sum_mem
  intro i _
  apply T.smul_mem
  exact le_iSup (fun i => LinearMap.range (f i)) i ⟨w, rfl⟩

set_option synthInstance.maxHeartbeats 80000 in
private def realCompactFiniteLieAction (hadm : Archimedean.IsAdmissible π.action K) :
    R.lieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ F := by
  let D := smoothLieAction R π
  let j : F →ₗ[ℂ] S := Submodule.inclusion (R.compactFinite_le_smoothVectors π hadm)
  let d (X : R.lieAlgebra) : Module.End ℂ F :=
    ((S).subtype.comp ((D X).comp j)).codRestrict F
      (fun v => R.lieDerivative_mem_compactFinite π hadm X v)
  have hd (X : R.lieAlgebra) (v : F) : j (d X v) = D X (j v) := rfl
  have hinj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun s : S => (s : π.Space)) h)
  exact {
    toFun := d
    map_add' := fun X Y => LinearMap.ext fun v => hinj (by simp [hd, map_add])
    map_smul' := fun c X => LinearMap.ext fun v => hinj (by simp [hd, map_smul])
    map_lie' := by
      intro X Y
      apply LinearMap.ext
      intro v
      apply hinj
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply, map_sub, hd]
      rw [D.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply] }

/-- The complexified differentiated action on the actual Cartan-finite vectors. -/
def compactFiniteLieAction (hadm : Archimedean.IsAdmissible π.action K) :
    R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F :=
  Langlands.Algebra.ComplexLieExtension.lie (R.realCompactFiniteLieAction π hadm)

/-- Along any curve through the identity with the given ambient initial velocity,
the orbit derivative of a compact-finite vector is the differentiated action. -/
theorem hasDerivAt_compactFiniteLieAction (hadm : Archimedean.IsAdmissible π.action K)
    (γ : ℝ → G) (X : R.lieAlgebra) (h₀ : γ 0 = 1)
    (hγ : HasDerivAt (fun t => ((R.toUnits (γ t) : 𝔸ˣ) : 𝔸)) (X : 𝔸) 0)
    (v : F) : HasDerivAt (fun t => π.action (γ t) v.val)
      ((R.compactFiniteLieAction π hadm ((1 : ℂ) ⊗ₜ[ℝ] X) v : F) : π.Space) 0 := by
  rw [compactFiniteLieAction, Langlands.Algebra.ComplexLieExtension.lie_tmul, one_smul]
  change HasDerivAt (fun t => π.action (γ t) v.val) (lieDerivative I π.action X v.val) 0
  let f := orbitMap π.action v.val
  have hf : MDifferentiableAt I 𝓘(ℝ, π.Space) f (γ 0) :=
    (R.compactFinite_le_smoothVectors π hadm v.property :
      Archimedean.IsSmoothVector I π.action v.val).mdifferentiableAt (by simp)
  let D : G → R.lieAlgebra →L[ℝ] π.Space := fun a => mfderiv I 𝓘(ℝ, π.Space) f a
  have h : HasFDerivAt (f ∘ γ) ((D (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 0 :=
    (hf.hasMFDerivAt.comp 0 (R.hasMFDerivAt_of_hasDerivAt_toUnits h₀ hγ)).hasFDerivAt
  have h' := HasFDerivAt.hasDerivAt h
  change HasDerivAt (f ∘ γ) (D 1 X) 0
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul, h₀] using h'

end Langlands.RealReductive.RealReductiveGroup
