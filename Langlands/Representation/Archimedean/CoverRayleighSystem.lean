import Langlands.Representation.Archimedean.CoverRadialMatrixCoefficient
import Langlands.Representation.RealReductive.RayleighEstimate

/-! # Symmetric infinitesimal operators on a finite central cover -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup
open scoped InnerProductSpace Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π

open Langlands.Analysis

private local instance : InnerProductSpace ℝ π.Space := InnerProductSpace.rclikeToReal ℂ _

/-- The infinitesimal action of a real direction multiplied by `I`. -/
def coverRayleighOp (X : R.lieAlgebra) : Module.End ℂ V :=
  Complex.I • D ((1 : ℂ) ⊗ₜ[ℝ] X)

local notation "U" => R.coverRayleighOp p hp π

/-- Transfer a symmetric derivative to a translated vector in a Hilbert pairing. -/
theorem inner_coverRayleighOp_translate (g : E) (X : R.lieAlgebra) (u v : V) :
    ⟪j (U X u), π.action g (j v)⟫_ℂ =
      ⟪j u, π.action g (j (U (R.adjoint (p g)⁻¹ X) v))⟫_ℂ := by
  have h := R.coverMatrixCoefficient_lie_eq_neg p hp π g (R.adjoint (p g)⁻¹ X) u v
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    show (1 : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) X = X from rfl,
    R.coverMatrixCoefficient_apply, R.coverMatrixCoefficient_apply] at h
  simp only [coverRayleighOp, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_I, h, neg_mul, mul_neg]

theorem inner_coverRayleighOp (X : R.lieAlgebra) (u v : V) :
    ⟪j (U X u), j v⟫_ℂ = ⟪j u, j (U X v)⟫_ℂ := by
  simpa only [map_one, inv_one,
    show (1 : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) X = X from rfl, one_apply_eq_self] using
    R.inner_coverRayleighOp_translate p hp π 1 X u v

variable {d : ℕ} (Y : Module.Basis (Fin d) ℝ R.lieAlgebra)

/-- Fixed Rayleigh system on the underlying real space of the compact-finite module. -/
def coverRayleighSystem : RayleighSystem Unit (Fin d) V π.Space where
  incl := (j).restrictScalars ℝ
  op i _ := (U (Y i)).restrictScalars ℝ
  symm i _ u v := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
    exact congrArg RCLike.re (R.inner_coverRayleighOp p hp π (Y i) u v)

local notation "S" => R.coverRayleighSystem p hp π Y

/-- Complex linear realization of the sum of squares. -/
def coverRayleighLaplacian : Module.End ℂ V := ∑ i, U (Y i) * U (Y i)

theorem coverRayleighLaplacian_apply (u : V) :
    R.coverRayleighLaplacian p hp π Y u = (S).laplace () u := by
  simp only [coverRayleighLaplacian, RayleighSystem.laplace, coverRayleighSystem,
    LinearMap.sum_apply, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]

variable {Y} {s : Fin d → ℝ}

theorem coverRayleighOp_eq_sum (hY : InfinitesimalBound.IsAdapted Y s)
    (X : R.lieAlgebra) (u : V) :
    U X u = ∑ i, R.lieTraceForm (Y i) X • (S).op i () u := by
  conv_lhs => rw [← Y.sum_repr X]
  simp only [coverRayleighOp, LinearMap.smul_apply, TensorProduct.tmul_sum,
    map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.one_tmul_smul, map_smul, LinearMap.smul_apply, repr_eq_lieTraceForm hY.orthonormal,
    smul_comm, ← IsScalarTower.algebraMap_smul ℂ (R.lieTraceForm (Y i) X)]
  rfl

/-- The norms of the translated derivatives give exactly the inverse adjoint energy. -/
theorem sum_norm_coverRayleighOp_translate (hY : InfinitesimalBound.IsAdapted Y s)
    (g : E) (v : V) :
    (∑ i, ‖π.action g (j (U (R.adjoint (p g)⁻¹ (Y i)) v))‖ ^ 2) =
      translatedRayleighEnergy Y S (p g) () v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ),
    R.coverRayleighOp_eq_sum p hp π hY]
  rfl

/-- The remaining input for weak translates is the translated test pairing
with a norm bound depending only on the group element. -/
theorem hasWeakRayleighTranslates_of_pairing (hY : InfinitesimalBound.IsAdapted Y s)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : V →ₗ[ℂ] W) (T : Module.End ℂ V)
    (h : ∀ g : E, ∃ C : ℝ, ∀ v, ∃ F : W, ‖F‖ ^ 2 ≤ C * ‖J v‖ ^ 2 ∧
      ∀ u, ⟪j (T u), π.action g (j v)⟫_ℂ = ⟪J u, F⟫_ℂ) :
    letI := InnerProductSpace.rclikeToReal ℂ W
    HasWeakRayleighTranslates Y S (J.restrictScalars ℝ) (T.restrictScalars ℝ) := by
  let := InnerProductSpace.rclikeToReal ℂ W
  intro a
  obtain ⟨g, rfl⟩ := hp.surjective a
  obtain ⟨C, hC⟩ := h g
  refine ⟨C, fun v => ?_⟩
  obtain ⟨F, hF, he⟩ := hC v
  refine ⟨π.action g (j v), fun i => π.action g (j (U (R.adjoint (p g)⁻¹ (Y i)) v)), F,
    ⟨fun i u => ?_, fun u => ?_⟩, ?_, R.sum_norm_coverRayleighOp_translate p hp π hY g v, hF⟩
  · exact congrArg RCLike.re (R.inner_coverRayleighOp_translate p hp π g (Y i) u v)
  · exact congrArg RCLike.re (he u)
  · change ‖π.action g (j v)‖ = ‖j v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

end Langlands.RealReductive.RealReductiveGroup
