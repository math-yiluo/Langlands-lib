import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Mathlib.LinearAlgebra.Trace

/-! # Relative cohomology and a trivial tensor factor -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped TensorProduct

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "ρM" => Representation.tprod ρ (Representation.trivial ℂ K M)
local notation "πM" => lieTensorRepresentation π (0 : L →ₗ⁅ℂ⁆ Module.End ℂ M)

private def trivialTensorInclusion : M →ₗ[ℂ] coefficientIntertwiners ρ π ρM πM where
  toFun m := ⟨(TensorProduct.mk ℂ V M).flip m, mem_coefficientIntertwiners.mpr
    ⟨fun k v => by simp [Representation.tprod_apply], fun X v => by simp⟩⟩
  map_add' m m' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact TensorProduct.tmul_add _ _ _
  map_smul' c m := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact TensorProduct.tmul_smul _ _ _

private def trivialTensorProjection (l : Module.Dual ℂ M) :
    coefficientIntertwiners ρM πM ρ π :=
  ⟨(TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V),
    mem_coefficientIntertwiners.mpr (by
      constructor
      · intro k
        have h : ((TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V)).comp (ρM k) =
            (ρ k).comp ((TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V)) := by
          apply TensorProduct.ext'
          intro v m
          simp [Representation.tprod_apply, LinearMap.lTensor_tmul]
        exact LinearMap.congr_fun h
      · intro X
        have h : ((TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V)).comp (πM X) =
            (π X).comp ((TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V)) := by
          apply TensorProduct.ext'
          intro v m
          simp [LinearMap.lTensor_tmul]
        exact LinearMap.congr_fun h)⟩

/-- Tensoring with an endomorphism of the trivial factor intertwines
the coefficient actions. -/
def trivialTensorCoefficientEnd (T : M →ₗ[ℂ] M) : coefficientIntertwiners ρM πM ρM πM :=
  ⟨T.lTensor V, mem_coefficientIntertwiners.mpr (by
    constructor
    · intro k
      have h : (T.lTensor V).comp (ρM k) = (ρM k).comp (T.lTensor V) := by
        apply TensorProduct.ext'
        intro v m
        simp [Representation.tprod_apply]
      exact LinearMap.congr_fun h
    · intro X
      have h : (T.lTensor V).comp (πM X) = (πM X).comp (T.lTensor V) := by
        apply TensorProduct.ext'
        intro v m
        simp [LinearMap.lTensor_tmul]
      exact LinearMap.congr_fun h)⟩

variable (P : HarishChandraPair K L) (q : ℕ)

local notation "H₀" => P.cohomology ρ π q
local notation "H₁" => P.cohomology ρM πM q
local notation "inc" => trivialTensorInclusion (M := M) ρ π
local notation "proj" => trivialTensorProjection (M := M) ρ π

private def tensorCohomologyInclusion : H₀ ⊗[ℂ] M →ₗ[ℂ] H₁ :=
  TensorProduct.lift ((P.cohomologyMapLinear q).comp inc).flip

private theorem tensorCohomologyInclusion_tmul (x : H₀) (m : M) :
    tensorCohomologyInclusion ρ π P q (x ⊗ₜ m) = P.cohomologyMap (inc m) q x :=
  rfl

private theorem cohomologyMap_projection_inclusion (l : Module.Dual ℂ M) (m : M) (x : H₀) :
    P.cohomologyMap (proj l) q (P.cohomologyMap (inc m) q x) = l m • x := by
  have h : coefficientIntertwinersComp (inc m) (proj l) =
      l m • coefficientIntertwinersId ρ π := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change (TensorProduct.rid ℂ V) (v ⊗ₜ l m) = l m • v
    exact TensorProduct.rid_tmul _ _
  change ((P.cohomologyMap (proj l) q).comp (P.cohomologyMap (inc m) q)) x = _
  rw [← P.cohomologyMap_comp, h]
  change P.cohomologyMapLinear q (l m • coefficientIntertwinersId ρ π) x = _
  rw [map_smul]
  change l m • P.cohomologyMap (coefficientIntertwinersId ρ π) q x = _
  rw [cohomologyMap_id, LinearMap.id_apply]

variable [Module.Finite ℂ M]

/-- A finite-dimensional trivial tensor factor passes through relative cohomology. -/
def cohomologyTrivialTensorEquiv : H₀ ⊗[ℂ] M ≃ₗ[ℂ] H₁ := by
  let b := Module.finBasis ℂ M
  have hsum (m : M) : ∑ i, b.coord i m • b i = m := b.sum_repr m
  let F := tensorCohomologyInclusion (M := M) ρ π P q
  let G : H₁ →ₗ[ℂ] H₀ ⊗[ℂ] M :=
    ∑ i, ((TensorProduct.mk ℂ H₀ M).flip (b i)).comp (P.cohomologyMap (proj (b.coord i)) q)
  have hGF : G.comp F = LinearMap.id := by
    apply TensorProduct.ext'
    intro x m
    simp only [LinearMap.comp_apply, G, LinearMap.sum_apply, LinearMap.flip_apply, F,
      tensorCohomologyInclusion_tmul, cohomologyMap_projection_inclusion, TensorProduct.mk_apply,
      LinearMap.id_apply]
    simp_rw [TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, hsum]
  have hFG : F.comp G = LinearMap.id := by
    have hcoeff : (∑ i, coefficientIntertwinersComp (proj (b.coord i)) (inc (b i))) =
        coefficientIntertwinersId ρM πM := by
      apply Subtype.ext
      apply TensorProduct.ext'
      intro v m
      simp only [Submodule.coe_sum, LinearMap.sum_apply]
      change (∑ i, (b.coord i m • v) ⊗ₜ[ℂ] b i) = v ⊗ₜ m
      simp_rw [TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum, hsum]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, G, LinearMap.sum_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, map_sum, F, tensorCohomologyInclusion_tmul]
    have he (i : Fin (Module.finrank ℂ M)) :
        P.cohomologyMap (inc (b i)) q (P.cohomologyMap (proj (b.coord i)) q x) =
          P.cohomologyMap (coefficientIntertwinersComp (proj (b.coord i)) (inc (b i))) q x :=
      (LinearMap.congr_fun (P.cohomologyMap_comp (proj (b.coord i)) (inc (b i)) q) x).symm
    simp_rw [he]
    change ∑ i, (P.cohomologyMapLinear q
      (coefficientIntertwinersComp (proj (b.coord i)) (inc (b i)))) x = x
    rw [← LinearMap.sum_apply, ← map_sum, hcoeff]
    change (P.cohomologyMap (coefficientIntertwinersId ρM πM) q) x = x
    rw [cohomologyMap_id, LinearMap.id_apply]
  exact LinearEquiv.ofLinearMap F G hFG hGF

theorem cohomologyTrivialTensorEquiv_tmul (x : H₀) (m : M) :
    cohomologyTrivialTensorEquiv ρ π P q (x ⊗ₜ m) = P.cohomologyMap (inc m) q x :=
  tensorCohomologyInclusion_tmul ρ π P q x m

theorem cohomologyTrivialTensorEquiv_intertwines (T : M →ₗ[ℂ] M) :
    (P.cohomologyMap (trivialTensorCoefficientEnd ρ π T) q).comp
        (cohomologyTrivialTensorEquiv ρ π P q).toLinearMap =
      (cohomologyTrivialTensorEquiv ρ π P q).toLinearMap.comp (T.lTensor H₀) := by
  apply TensorProduct.ext'
  intro x m
  have h : coefficientIntertwinersComp (inc m) (trivialTensorCoefficientEnd ρ π T) =
      inc (T m) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    cohomologyTrivialTensorEquiv_tmul]
  rw [← h, P.cohomologyMap_comp]
  rfl

/-- The trace of an endomorphism of the trivial factor in cohomology is
its trace times the dimension of cohomology without the factor. -/
theorem trace_cohomologyMap_trivialTensor [Module.Finite ℂ H₀] (T : M →ₗ[ℂ] M) :
    LinearMap.trace ℂ H₁ (P.cohomologyMap (trivialTensorCoefficientEnd ρ π T) q) =
      (Module.finrank ℂ H₀ : ℂ) * LinearMap.trace ℂ M T := by
  let e := cohomologyTrivialTensorEquiv (M := M) ρ π P q
  have he : P.cohomologyMap (trivialTensorCoefficientEnd ρ π T) q = e.conj (T.lTensor H₀) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    have h := LinearMap.congr_fun (cohomologyTrivialTensorEquiv_intertwines ρ π P q T) y
    change _ = e (T.lTensor H₀ (e.symm (e y)))
    rw [e.symm_apply_apply]
    exact h
  rw [he, LinearMap.trace_conj']
  change LinearMap.trace ℂ (H₀ ⊗[ℂ] M) (TensorProduct.map LinearMap.id T) = _
  rw [LinearMap.trace_tensorProduct']
  exact congrArg (· * LinearMap.trace ℂ M T) (LinearMap.trace_one ℂ H₀)

end Langlands.Archimedean.HarishChandraPair
