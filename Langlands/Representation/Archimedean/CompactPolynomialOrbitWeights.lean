import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.Archimedean.PolynomialIntertwiningGrowth

/-! # Polynomial orbit weights and ranks of compact averages -/

open Function Langlands.Algebra Langlands.Algebra.PolynomialRepresentation MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Langlands.Archimedean

section PolynomialWeights

variable {J X ι : Type*} [Group J] [TopologicalSpace J] [AddCommGroup X] [Module ℂ X]
  [Fintype ι] (b : Module.Basis ι ℂ X) (ρ : Representation ℂ J X)
  (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun k ↦ l (ρ k v))

local notation "F" => MvPolynomial.homogeneousSubmodule ι ℂ

private noncomputable def generatorPower (x : X) (n : ℕ) : F n :=
  ⟨(generator b x) ^ n, by
    change ((generator b x) ^ n).IsHomogeneous n
    have h : generator b x ∈ F 1 := by
      rw [← b.sum_repr x, map_sum]
      exact (F 1).sum_mem fun i _ ↦ by
        rw [map_smul, generator_basis]
        exact (F 1).smul_mem _ (MvPolynomial.isHomogeneous_X ℂ i)
    simpa only [Nat.one_mul, Nat.mul_one] using
      (show (generator b x).IsHomogeneous 1 from h).pow n⟩

/-- Evaluate dual homogeneous polynomials on powers of a translated generator. -/
noncomputable def homogeneousOrbitWeights (x : X) (n : ℕ) :
    Module.Dual ℂ (F n) →ₗ[ℂ] C(J, ℂ) where
  toFun l :=
    ⟨fun k ↦ l (homogeneousAction b ρ n k (generatorPower b x n)),
      continuous_homogeneousAction_coefficient b ρ hρ n (generatorPower b x n) l⟩
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.ext fun _ ↦ rfl

theorem homogeneousOrbitWeights_translate (x : X) (n : ℕ) (k y : J)
    (l : Module.Dual ℂ (F n)) :
    homogeneousOrbitWeights b ρ hρ x n ((homogeneousAction b ρ n).dual k l) y =
      homogeneousOrbitWeights b ρ hρ x n l (k⁻¹ * y) := by
  let θ := homogeneousAction b ρ n
  change l (θ k⁻¹ (θ y (generatorPower b x n))) = l (θ (k⁻¹ * y) (generatorPower b x n))
  rw [map_mul, Module.End.mul_apply]

theorem exists_homogeneousOrbitWeights_eq_pow (x : X) (l : X →ₗ[ℂ] ℂ) (n : ℕ) :
    ∃ u : Module.Dual ℂ (F n),
      homogeneousOrbitWeights b ρ hρ x n u = (⟨fun k ↦ l (ρ k x), hρ x l⟩ : C(J, ℂ)) ^ n := by
  let p : MvPolynomial ι ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun i ↦ l (b i))
  have hl : p.toLinearMap.comp (generator b) = l := b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, generator_basis, p, MvPolynomial.aeval_X]
  refine ⟨p.toLinearMap.comp (F n).subtype, ContinuousMap.ext fun k ↦ ?_⟩
  change p (algebraMapAt b ρ k ((generator b x) ^ n)) = (l (ρ k x)) ^ n
  rw [map_pow, algebraMapAt_generator, map_pow]
  exact congrArg (· ^ n) (DFunLike.congr_fun hl (ρ k x))

end PolynomialWeights

section Rank

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (R : G →* (E →L[ℂ] E)) (hR : IsContinuousRepresentation R)
  {U : Type*} [AddCommGroup U] [Module ℂ U] (τ : Representation ℂ K U)
  (W : U →ₗ[ℂ] C(K, ℂ)) (hW : ∀ (k y : K) (u : U), W (τ k u) y = W u (k⁻¹ * y))

local notation "j" => (ContinuousMap.mk Subtype.val continuous_subtype_val : C(K, G))
local notation "σ" => normCompactRepresentation K R

include hW in
private noncomputable def weightedOrbitIntertwiner (v : E) : τ.IntertwiningMap σ := by
  have hint (u : U) : Integrable (fun k : K ↦ W u k • R (k : G) v) ν :=
    integrable_compactWeightedOrbit ν R hR j (W u) v
  let T : U →ₗ[ℂ] E :=
    { toFun := fun u ↦ ∫ k, W u k • R (k : G) v ∂ν
      map_add' := fun u z ↦ by
        simp only [map_add, ContinuousMap.add_apply, add_smul, integral_add (hint u) (hint z)]
      map_smul' := fun c u ↦ by
        simp only [map_smul, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_smul, integral_smul] }
  refine ⟨T, fun k ↦ LinearMap.ext fun u ↦ ?_⟩
  change (∫ y, W (τ k u) y • R (y : G) v ∂ν) =
    R (k : G) (∫ y, W u y • R (y : G) v ∂ν)
  rw [← integral_mul_left_eq_self _ k, ← (R (k : G)).integral_comp_comm (hint u)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    change W (τ k u) (k * y) • R ((k * y : K) : G) v =
      R (k : G) (W u y • R (y : G) v)
    rw [hW, inv_mul_cancel_left, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, map_smul])

include hW in
/-- For a fixed weight, the range of its average is contained in the image of
evaluation at that weight on the space of intertwiners. -/
theorem finiteDimensional_finrank_range_compactWeightedOrbit
    [FiniteDimensional ℂ (τ.IntertwiningMap σ)] (u : U) :
    FiniteDimensional ℂ (compactWeightedOrbit ν R hR j (W u)).toLinearMap.range ∧
      Module.finrank ℂ (compactWeightedOrbit ν R hR j (W u)).toLinearMap.range ≤
        Module.finrank ℂ (τ.IntertwiningMap σ) := by
  let ev : τ.IntertwiningMap σ →ₗ[ℂ] E :=
    { toFun := fun T ↦ T u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : (compactWeightedOrbit ν R hR j (W u)).toLinearMap.range ≤ ev.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨weightedOrbitIntertwiner K ν R hR τ W hW v, rfl⟩
  exact ⟨Submodule.finiteDimensional_of_le hle,
    (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ev)⟩

variable {X ι : Type*} [AddCommGroup X] [Module ℂ X] [Fintype ι]
  (b : Module.Basis ι ℂ X) (ρ : Representation ℂ K X)
  (hρ : ∀ (v : X) (l : X →ₗ[ℂ] ℂ), Continuous fun k ↦ l (ρ k v))

include hρ in
/-- A polynomial multiplicity bound gives a polynomial rank bound on averages
with powers of a fixed compact coefficient. -/
theorem exists_polynomialRank_compactWeightedOrbit_pow
    (h : HasPolynomialIntertwiningGrowth b ρ σ) (x : X) (l : X →ₗ[ℂ] ℂ) :
    ∃ C d : ℕ, ∀ n : ℕ,
      let a := compactWeightedOrbit ν R hR j ((⟨fun k ↦ l (ρ k x), hρ x l⟩ : C(K, ℂ)) ^ n)
      FiniteDimensional ℂ a.toLinearMap.range ∧ Module.finrank ℂ a.toLinearMap.range ≤ C * (n + 1) ^ d := by
  obtain ⟨C, d, h⟩ := h
  refine ⟨C, d, fun n ↦ ?_⟩
  let θ := (homogeneousAction b ρ n).dual
  let F := homogeneousOrbitWeights b ρ hρ x n
  let : FiniteDimensional ℂ (θ.IntertwiningMap σ) := (h n).1
  obtain ⟨u, hu⟩ := exists_homogeneousOrbitWeights_eq_pow b ρ hρ x l n
  have hr := finiteDimensional_finrank_range_compactWeightedOrbit K ν R hR θ F
    (homogeneousOrbitWeights_translate b ρ hρ x n) u
  change F u = (⟨fun k ↦ l (ρ k x), hρ x l⟩ : C(K, ℂ)) ^ n at hu
  rw [hu] at hr
  exact ⟨hr.1, hr.2.trans (h n).2⟩

end Rank

end Langlands.Archimedean
