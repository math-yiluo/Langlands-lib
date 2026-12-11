import Langlands.Representation.RealReductive.IndexDensityStatement
import Langlands.Representation.RealReductive.IndexRepresentation
import Langlands.LinearAlgebra.ExteriorPowerTraceDeterminant

/-!
# Proof of the character-times-determinant form of the index density

This file proves `IndexDensityStatement`. Write `τ_q(k) = Λ^q Ad(k)|_{𝔭⁻} ⊗ σ_K(k)`, so that
`φ_E(k) = ∑_q (−1)^q tr τ_q(k⁻¹)` on `K` (`indexDensity_coe`).

* (a) The trace of a tensor product is the product of the traces, and
  `∑_q (−1)^q tr Λ^q A = det(1 − A)` (`exteriorPowerTraceDeterminant`).
* (b) The coefficients of `τ_q` are continuous when those of `σ_K` are, so the traces are.
* (c) `tr τ_q(k x⁻¹ k⁻¹) = tr τ_q(x⁻¹)` by `tr(AB) = tr(BA)`.
* (d) `φ_E(k x) = ∑_q (−1)^q tr(τ_q(x⁻¹) τ_q(k⁻¹))` is the value at `(τ_q(k⁻¹))_q` of a linear
  map from the finite-dimensional space `∏_q End(Λ^q 𝔭⁻ ⊗ E)` to functions on `K`, so the left
  translates lie in a finite-dimensional space.
-/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section TraceIdentities

variable {K : Type*} [Group K] {W : Type*} [AddCommMonoid W] [Module ℂ W]

/-- The trace of `ρ(g⁻¹)` is invariant under conjugating `g`. -/
theorem trace_representation_conj_inv (ρ : Representation ℂ K W) (k x : K) :
    LinearMap.trace ℂ W (ρ (k * x * k⁻¹)⁻¹) = LinearMap.trace ℂ W (ρ x⁻¹) := by
  rw [show (k * x * k⁻¹)⁻¹ = k * x⁻¹ * k⁻¹ by group, map_mul ρ, map_mul ρ,
    LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul ρ, inv_mul_cancel, map_one, one_mul]

/-- `ρ((k x)⁻¹) = ρ(x⁻¹) ρ(k⁻¹)`. -/
theorem representation_mul_inv (ρ : Representation ℂ K W) (k x : K) :
    ρ (k * x)⁻¹ = ρ x⁻¹ * ρ k⁻¹ := by
  rw [mul_inv_rev, map_mul ρ]

/-- For representations `τ_q` of a group on finite free modules, the left translates of
`x ↦ ∑_q c_q tr τ_q(x⁻¹)` span a finitely generated space: in a basis, the translate by `k` is
`x ↦ ∑_q c_q tr([τ_q(x⁻¹)] [τ_q(k⁻¹)])`, the image of the matrices `[τ_q(k⁻¹)]` under the
linear maps `M ↦ (x ↦ tr([τ_q(x⁻¹)] M))` on the finite-dimensional matrix spaces. -/
theorem span_translates_trace_fg (s : Finset ℕ) (c : ℕ → ℂ) (W : ℕ → Type*)
    [∀ q, AddCommMonoid (W q)] [∀ q, Module ℂ (W q)] [∀ q, Module.Free ℂ (W q)]
    [∀ q, Module.Finite ℂ (W q)] (τ : ∀ q, Representation ℂ K (W q)) :
    (Submodule.span ℂ (Set.range fun k : K => fun x : K =>
      ∑ q ∈ s, c q * LinearMap.trace ℂ (W q) (τ q (k * x)⁻¹))).FG := by
  classical
  let b := fun q => Module.Free.chooseBasis ℂ (W q)
  let Ψ : ∀ q, Matrix (Module.Free.ChooseBasisIndex ℂ (W q))
      (Module.Free.ChooseBasisIndex ℂ (W q)) ℂ →ₗ[ℂ] (K → ℂ) := fun q =>
    LinearMap.pi fun x => Matrix.traceLinearMap _ ℂ ℂ ∘ₗ
      LinearMap.mulLeft ℂ (LinearMap.toMatrix (b q) (b q) (τ q x⁻¹))
  let T := s.sup fun q => LinearMap.range (Ψ q)
  have hT : T.FG := Submodule.fg_finset_sup s _ fun q _ => by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  have hle : Submodule.span ℂ (Set.range fun k : K => fun x : K =>
      ∑ q ∈ s, c q * LinearMap.trace ℂ (W q) (τ q (k * x)⁻¹)) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h : (fun x : K => ∑ q ∈ s, c q * LinearMap.trace ℂ (W q) (τ q (k * x)⁻¹)) =
        ∑ q ∈ s, c q • Ψ q (LinearMap.toMatrix (b q) (b q) (τ q k⁻¹)) := by
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_inv_rev, map_mul,
        LinearMap.trace_eq_matrix_trace ℂ (b q), LinearMap.toMatrix_mul]
      rfl
    rw [SetLike.mem_coe]
    beta_reduce
    rw [h]
    exact Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _
      (Finset.le_sup (f := fun q => LinearMap.range (Ψ q)) hq (LinearMap.mem_range_self _ _))
  rw [Submodule.fg_iff_finiteDimensional] at hT ⊢
  exact Submodule.finiteDimensional_of_le hle

end TraceIdentities

variable (R : RealReductiveGroup 𝔸 G) (Hg : HermitianGrading R.harishChandraPair)
  {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  (σK : Representation ℂ R.maximalCompact E)

/-- `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹)|_{𝔭⁻})` on `K`. -/
theorem indexDensity_eq_trace_mul_det (k : R.maximalCompact) :
    R.indexDensity Hg σK (k : G) =
      LinearMap.trace ℂ E (σK k⁻¹) * LinearMap.det (1 - Hg.minusAd k⁻¹) := by
  rw [indexDensity_coe]
  simp_rw [HermitianGrading.indexRep_apply, LinearMap.trace_tensorProduct']
  have h1 := Langlands.LinearAlgebra.exteriorPowerTraceDeterminant ℂ Hg.minus
    (Hg.minusAd k⁻¹)
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- `φ_E` is continuous on `K` when the coefficients of `σ_K` are. -/
theorem continuous_indexDensity
    (hσ : ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k : R.maximalCompact => ℓ (σK k e)) :
    Continuous fun k : R.maximalCompact => R.indexDensity Hg σK (k : G) := by
  simp_rw [indexDensity_coe]
  refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
  exact continuous_trace_of_coefficient (fun k : R.maximalCompact => Hg.indexRep σK q k⁻¹)
    fun w ℓ => (continuous_indexRep_coefficient R Hg σK hσ q w ℓ).comp continuous_inv

omit [FiniteDimensional ℂ E] in
/-- `φ_E` is a class function on `K`. -/
theorem indexDensity_conj (k x : R.maximalCompact) :
    R.indexDensity Hg σK ((k : G) * x * (k : G)⁻¹) = R.indexDensity Hg σK (x : G) := by
  have hk : ((k : G) * x * (k : G)⁻¹) = ((k * x * k⁻¹ : R.maximalCompact) : G) := rfl
  refine (congrArg (R.indexDensity Hg σK) hk).trans ?_
  refine (indexDensity_coe R Hg σK (k * x * k⁻¹)).trans
    ((Finset.sum_congr rfl fun q _ => ?_).trans (indexDensity_coe R Hg σK x).symm)
  exact congrArg _ (trace_representation_conj_inv (Hg.indexRep σK q) k x)

/-- The left translates of `φ_E` restricted to `K` span a finite-dimensional space. -/
theorem indexDensity_translates_fg :
    (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      fun x : R.maximalCompact => R.indexDensity Hg σK ((k : G) * x))).FG := by
  have h : (fun k : R.maximalCompact => fun x : R.maximalCompact =>
      R.indexDensity Hg σK ((k : G) * x)) = fun k x =>
      ∑ q ∈ Finset.range (Module.finrank ℂ Hg.minus + 1), (-1 : ℂ) ^ q *
        LinearMap.trace ℂ (⋀[ℂ]^q Hg.minus ⊗[ℂ] E) (Hg.indexRep σK q (k * x)⁻¹) := by
    funext k x
    exact indexDensity_coe R Hg σK (k * x)
  rw [h]
  exact span_translates_trace_fg _ (fun q => (-1 : ℂ) ^ q)
    (fun q => ⋀[ℂ]^q Hg.minus ⊗[ℂ] E) fun q => Hg.indexRep σK q

/-- **The index density** is `tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹)|_{𝔭⁻})` on `K`, continuous when the
coefficients of `σ_K` are, a class function on `K`, and `K`-finite. -/
theorem indexDensity_trace_mul_det (R : RealReductiveGroup 𝔸 G) :
    IndexDensityStatement.{u, v, w} R := by
  intro Hg E _ _ _ σK
  exact ⟨indexDensity_eq_trace_mul_det R Hg σK, continuous_indexDensity R Hg σK,
    indexDensity_conj R Hg σK, indexDensity_translates_fg R Hg σK⟩

end Langlands.RealReductive
