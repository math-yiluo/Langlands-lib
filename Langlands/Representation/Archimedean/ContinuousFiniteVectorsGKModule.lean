import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The `K`-finite vectors of a representation on a normed space as a `(𝔤, K)`-module

Let `α : K →* (X →L[ℂ] X)` be a representation of a group `K` by continuous operators on a
complex normed space `X`. `continuousFinite α` is the subrepresentation of its `K`-finite
vectors (`FiniteVectors.subrepresentation`): the vectors whose orbit spans a finite-dimensional
subspace.

Let `P` be pair data `(𝔤, K)` (`HarishChandraPair K L`), give `K` a topology, assume that
`k ↦ α(k) x` is continuous for every `x`, and let `π` be a Lie algebra action of `L` on the
`K`-finite vectors such that, along every curve `γ` with `P.IsTangent γ Y`, the curve
`t ↦ α(γ(t)) v` in `X` has derivative `π(Y) v` at `0`, and `α(k) π(Y) v = π(Ad(k) Y) α(k) v`.
Then `(α|_{X_K}, π)` is a `(𝔤, K)`-module in the sense of `HarishChandraPair.IsGKModule`
(`HarishChandraPair.isGKModule_continuousFinite`).

The point is that `IsGKModule` tests continuity and derivatives against all linear functionals,
continuous or not: on the finite-dimensional orbit span of a `K`-finite vector every linear
functional is continuous, and the orbit span, being closed, contains the derivative.
See `ContinuousFiniteVectorsGKModule.md`.
-/

noncomputable section

open Filter Topology

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Group K] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (α : K →* (X →L[ℂ] X))

/-- The `K`-finite vectors of `α`: those whose orbit spans a finite-dimensional subspace. -/
abbrev continuousFinite :=
  FiniteVectors.subrepresentation (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp α)

variable {α}

/-- Every `K`-finite vector is `K`-finite for the restricted action on `K`-finite vectors. -/
theorem isFiniteVector_continuousFinite (v : (continuousFinite α).toSubmodule) :
    FiniteVectors.IsFiniteVector (continuousFinite α).toRepresentation v := by
  let ρ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp α
  have hmap := FiniteVectors.map_orbitSpan (FiniteVectors.inclusion ρ) v
  have hfin : Module.Finite ℂ (FiniteVectors.orbitSpan ρ (v : X)) := v.2
  have hinj : Function.Injective (FiniteVectors.inclusion ρ).toLinearMap :=
    FiniteVectors.inclusion_injective ρ
  let e := Submodule.equivMapOfInjective _ hinj
    (FiniteVectors.orbitSpan (FiniteVectors.representation ρ) v)
  have : Module.Finite ℂ
      ((FiniteVectors.orbitSpan (FiniteVectors.representation ρ) v).map
        (FiniteVectors.inclusion ρ).toLinearMap) := by
    rw [hmap]
    exact hfin
  exact Module.Finite.equiv e.symm

/-- The orbit span of a `K`-finite vector inside the `K`-finite vectors. -/
abbrev finiteOrbitSpan (v : (continuousFinite α).toSubmodule) :
    Submodule ℂ (continuousFinite α).toSubmodule :=
  FiniteVectors.orbitSpan (continuousFinite α).toRepresentation v

theorem isClosed_finiteOrbitSpan (v : (continuousFinite α).toSubmodule) :
    IsClosed (finiteOrbitSpan v : Set (continuousFinite α).toSubmodule) := by
  have : FiniteDimensional ℂ (finiteOrbitSpan v) := isFiniteVector_continuousFinite v
  exact Submodule.closed_of_finiteDimensional _

/-- A linear functional on the `K`-finite vectors is continuous on an orbit span. -/
def finiteOrbitFunctional (v : (continuousFinite α).toSubmodule)
    (ℓ : (continuousFinite α).toSubmodule →ₗ[ℂ] ℂ) : finiteOrbitSpan v →L[ℂ] ℂ :=
  have : FiniteDimensional ℂ (finiteOrbitSpan v) := isFiniteVector_continuousFinite v
  LinearMap.toContinuousLinearMap (ℓ.comp (finiteOrbitSpan v).subtype)

/-- The orbit map of a `K`-finite vector, with values in its orbit span. -/
def finiteOrbitCurve (v : (continuousFinite α).toSubmodule) (k : K) : finiteOrbitSpan v :=
  ⟨(continuousFinite α).toRepresentation k v,
    FiniteVectors.action_mem_orbitSpan _ k v⟩

theorem finiteOrbitCurve_coe (v : (continuousFinite α).toSubmodule) (k : K) :
    (((finiteOrbitCurve v k : (continuousFinite α).toSubmodule)) : X) = α k v :=
  rfl

theorem continuous_finiteOrbitCurve [TopologicalSpace K]
    (hcont : ∀ x : X, Continuous fun k => α k x) (v : (continuousFinite α).toSubmodule) :
    Continuous (finiteOrbitCurve (α := α) v) :=
  ((hcont v).subtype_mk _).subtype_mk _

namespace HarishChandraPair

variable [TopologicalSpace K] {L : Type*} [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)

/-- **The `K`-finite vectors form a `(𝔤, K)`-module.** Let `α` act on a complex normed space
`X` with `k ↦ α(k) x` continuous, and let `π` be a Lie algebra action on the `K`-finite vectors
such that the curve `t ↦ α(γ(t)) v` has derivative `π(Y) v` at `0` in `X` along every tangent
curve `γ` with tangent vector `Y`, and `α(k) π(Y) v = π(Ad(k) Y) α(k) v`. Then
`(α|_{X_K}, π)` is a `(𝔤, K)`-module for `P`. -/
theorem isGKModule_continuousFinite (hcont : ∀ x : X, Continuous fun k => α k x)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite α).toSubmodule)
    (hderiv : ∀ (γ : ℝ → K) (Y : L), P.IsTangent γ Y → ∀ v : (continuousFinite α).toSubmodule,
      HasDerivAt (fun t => α (γ t) (v : X)) (π Y v : X) 0)
    (had : ∀ (k : K) (Y : L) (v : (continuousFinite α).toSubmodule),
      α k (π Y v : X) = (π (P.ad k Y) ((continuousFinite α).toRepresentation k v) : X)) :
    P.IsGKModule (continuousFinite α).toRepresentation π := by
  refine ⟨isFiniteVector_continuousFinite, fun v ℓ => ?_, fun γ Y hγ v ℓ => ?_,
    fun k Y v => Subtype.ext (had k Y v)⟩
  · exact (finiteOrbitFunctional v ℓ).continuous.comp (continuous_finiteOrbitCurve hcont v)
  · -- the derivative lies in the orbit span
    let ρ := (continuousFinite α).toRepresentation
    have hslope : Tendsto (slope (fun t => ρ (γ t) v) 0) (𝓝[≠] 0) (𝓝 (π Y v)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hderiv γ Y hγ v)
      refine tendsto_subtype_rng.mpr ?_
      exact h.congr fun t => rfl
    have hmem : π Y v ∈ finiteOrbitSpan v := by
      refine (isClosed_finiteOrbitSpan v).mem_of_tendsto hslope
        (Eventually.of_forall fun t => ?_)
      simp only [slope, vsub_eq_sub, SetLike.mem_coe]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (FiniteVectors.action_mem_orbitSpan _ _ _) (FiniteVectors.action_mem_orbitSpan _ _ _))
    have hcurve : HasDerivAt (finiteOrbitCurve (α := α) v ∘ γ) ⟨π Y v, hmem⟩ 0 := by
      refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_subtype_rng.mpr ?_)
      refine hslope.congr fun t => ?_
      simp [slope, vsub_eq_sub, finiteOrbitCurve, ρ]
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((finiteOrbitFunctional v ℓ).hasFDerivAt.restrictScalars ℝ) hcurve

end HarishChandraPair

end Langlands.Archimedean
