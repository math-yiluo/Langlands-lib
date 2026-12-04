import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthReductionProof
import Langlands.Geometry.Manifold.LieGroupEllipticEstimateProof

/-! # Derivative bounds for polynomial kernels of a Lie group sum of squares -/

noncomputable section

open scoped Classical ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Geometry.Manifold

open Langlands.Automorphic.UniformGrowthReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {m : ℕ}

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "R" => MonoidAlgebra ℂ (FreeMonoid (Fin m))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (X : Fin m → GroupLieAlgebra 𝓘(ℝ, E) G)
  (D : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] Module.End ℂ V)
  (e : V →ₗ[ℂ] (G → ℂ))
  (hD : ∀ Y v x, groupDirectionalValue 𝓘(ℝ, E) Y (e v) x = e (D Y v) x)

private def wordOperators : R →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ (Module.End ℂ V) _ (FreeMonoid.lift fun i => D (X i))

include hD in
omit [FiniteDimensional ℝ E] in
private theorem wordOperators_pullback (P : R) (v : V) :
    lieWordAction (E := E) (H := G) X P (e v) =
      e (wordOperators (E := E) (G := G) X D P v) := by
  induction P using MonoidAlgebra.induction_linear with
  | zero => rw [lieWordAction_zero, map_zero, LinearMap.zero_apply, map_zero]
  | add P Q hp hq =>
    rw [lieWordAction_add (E := E) (H := G), hp, hq, map_add, LinearMap.add_apply, map_add]
  | single w c =>
    rw [lieWordAction_single, wordOperators, MonoidAlgebra.lift_single, LinearMap.smul_apply, map_smul]
    congr 1
    induction w using FreeMonoid.inductionOn' generalizing v with
    | one => rw [lieWordDerivative_one, map_one, Module.End.one_apply]
    | of_mul i w ih =>
      rw [lieWordDerivative_of_mul, ih, map_mul, FreeMonoid.lift_eval_of, Module.End.mul_apply]
      exact funext (hD (X i) _)

private def squareWords : R :=
  ∑ i : Fin m, MonoidAlgebra.single (FreeMonoid.of i * FreeMonoid.of i) 1

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem wordOperators_squareWords :
    wordOperators (E := E) (G := G) X D squareWords = ∑ i : Fin m, D (X i) ^ 2 := by
  simp only [squareWords, wordOperators, map_sum, MonoidAlgebra.lift_single, one_smul,
    map_mul, FreeMonoid.lift_eval_of, pow_two]

private theorem squareWords_homogeneous : IsHomogeneous (squareWords (m := m)) 2 := by
  intro w hw
  rw [squareWords, MonoidAlgebra.coeff_sum] at hw
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  rw [MonoidAlgebra.coeff_single] at hi
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi), FreeMonoid.length_mul,
    FreeMonoid.length_of]

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem squareWords_symbol_pow_ne_zero (hX : Submodule.span ℝ (Set.range X) = ⊤)
    {ξ : 𝔤 →ₗ[ℝ] ℝ} (hξ : ξ ≠ 0) (k : ℕ) :
    lieWordSymbol (E := E) (H := G) X ξ (squareWords ^ k) ≠ 0 := by
  have hsym : lieWordSymbol (E := E) (H := G) X ξ squareWords =
      ((∑ i : Fin m, ξ (X i) ^ 2 : ℝ) : ℂ) := by
    simp only [squareWords, map_sum, lieWordSymbol, MonoidAlgebra.lift_single, one_smul,
      map_mul, FreeMonoid.lift_eval_of]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  have hex : ∃ i, ξ (X i) ≠ 0 := by
    by_contra! h
    apply hξ
    have hker : ⊤ ≤ LinearMap.ker ξ := by
      rw [← hX, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (h i)
    exact LinearMap.ext fun Y => LinearMap.mem_ker.mp (hker (show Y ∈ (⊤ : Submodule ℝ 𝔤) from trivial))
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ i : Fin m, ξ (X i) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
  rw [map_pow, hsym]
  exact pow_ne_zero _ (by exact_mod_cast hpos.ne')

include hD in
/-- In the bounded solutions of a monic polynomial in the sum of squares of
spanning real directions, every first derivative has a uniform supremum bound. -/
theorem exists_directional_bound_of_squareSum_polynomial
    (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (he : ∀ v, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (e v))
    (p : Polynomial ℂ) (hp : p.Monic) (Y : 𝔤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V,
      Polynomial.aeval (∑ i : Fin m, D (X i) ^ 2) p v = 0 →
      (∀ x, ‖e v x‖ ≤ 1) → ∀ x, ‖e (D Y v) x‖ ≤ C := by
  let k := p.natDegree
  let Ptop : R := squareWords ^ k
  let Plow : R := ∑ j ∈ Finset.range k, p.coeff j • squareWords ^ j
  have hsum : Ptop + Plow = Polynomial.aeval squareWords p := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul]
    exact add_comm Ptop Plow
  have htop : ∀ w ∈ Ptop.coeff.support, w.length = 2 * k := squareWords_homogeneous.pow k
  have hlow : ∀ w ∈ Plow.coeff.support, w.length < 2 * k :=
    isLower_sum _ _ _ fun j hj => ((squareWords_homogeneous.pow j).smul _).isLower
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) (by decide))
  have hcoord (i : Fin m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V,
      Polynomial.aeval (∑ i : Fin m, D (X i) ^ 2) p v = 0 →
      (∀ x, ‖e v x‖ ≤ 1) → ∀ x, ‖e (D (X i) v) x‖ ≤ C := by
    let Q : R := MonoidAlgebra.single (FreeMonoid.of i) 1
    obtain ⟨B, C, _, hC, hbound⟩ := lieGroupEllipticInteriorEstimate E G m (2 * k) X
      Ptop Plow htop hlow
      (fun ξ hξ => squareWords_symbol_pow_ne_zero (E := E) (G := G) X hX hξ k) Q
    refine ⟨C, hC, fun v hv hvB x => ?_⟩
    let ψ : G → ℂ := fun g => e v (x * g)
    have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ψ := (he v).comp (contMDiff_const.mul contMDiff_id)
    have hkill (g : G) : lieWordAction (E := E) (H := G) X (Ptop + Plow) ψ g = 0 := by
      dsimp only [ψ]
      rw [lieWordAction_leftTranslation, wordOperators_pullback X D e hD,
        hsum, ← Polynomial.aeval_algHom_apply, wordOperators_squareWords, hv, map_zero]
      rfl
    have h := hbound ψ hψ hkill 1 (fun g _ => hvB (x * g))
    dsimp only [ψ] at h
    rw [lieWordAction_leftTranslation, mul_one, wordOperators_pullback X D e hD,
      wordOperators, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of, mul_one] at h
    exact h
  choose C hC hbound using hcoord
  have hY : Y ∈ Submodule.span ℝ (Set.range X) := by rw [hX]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY
  refine ⟨∑ i, ‖a i‖ * C i, Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hC i),
    fun v hv hb x => ?_⟩
  have heq : e (D Y v) x = ∑ i, a i • e (D (X i) v) x := by
    rw [← ha]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hbound i v hv hb x) (norm_nonneg _)

end Langlands.Geometry.Manifold
