import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthReductionProof
import Langlands.Geometry.Manifold.LieGroupEllipticEstimateProof

/-!
# Local word bounds for polynomial kernels of a Lie group sum of squares

On a Lie group `G`, let `D` be a real-linear action of the Lie algebra on a complex vector space
`V`, realized on smooth functions through `e : V → (G → ℂ)` so that `D Y` becomes the right
derivative along `Y`. If `v` is killed by a monic polynomial in `∑ D(X i)²` for spanning
directions `X i`, then every iterated derivative of `e v` at `x` is bounded by a constant times
the supremum of `|e v|` on `x K` for a fixed compact set `K`. See the paired Markdown.
-/

noncomputable section

open scoped Classical ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold.SquareSumWordBound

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

/-- The action of word combinations in the letters `Fin m` on `V`, the letter `i` acting by
`D (X i)`. -/
def wordOperators : R →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ (Module.End ℂ V) _ (FreeMonoid.lift fun i => D (X i))

omit [FiniteDimensional ℝ E] in
theorem wordOperators_pullback
    (hD : ∀ Y v x, groupDirectionalValue 𝓘(ℝ, E) Y (e v) x = e (D Y v) x) (P : R) (v : V) :
    lieWordAction (E := E) (H := G) X P (e v) =
      e (wordOperators (E := E) (G := G) X D P v) := by
  induction P using MonoidAlgebra.induction_linear with
  | zero => rw [lieWordAction_zero, map_zero, LinearMap.zero_apply, map_zero]
  | add P Q hp hq =>
    rw [lieWordAction_add (E := E) (H := G), hp, hq, map_add, LinearMap.add_apply, map_add]
  | single w c =>
    rw [lieWordAction_single, wordOperators, MonoidAlgebra.lift_single, LinearMap.smul_apply,
      map_smul]
    congr 1
    induction w using FreeMonoid.inductionOn' generalizing v with
    | one => rw [lieWordDerivative_one, map_one, Module.End.one_apply]
    | of_mul i w ih =>
      rw [lieWordDerivative_of_mul, ih, map_mul, FreeMonoid.lift_eval_of, Module.End.mul_apply]
      exact funext (hD (X i) _)

/-- The sum of the squares of the letters, `∑ i, [i, i]`. -/
def squareWords : R :=
  ∑ i : Fin m, MonoidAlgebra.single (FreeMonoid.of i * FreeMonoid.of i) 1

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem wordOperators_squareWords :
    wordOperators (E := E) (G := G) X D squareWords = ∑ i : Fin m, D (X i) ^ 2 := by
  simp only [squareWords, wordOperators, map_sum, MonoidAlgebra.lift_single, one_smul,
    map_mul, FreeMonoid.lift_eval_of, pow_two]

theorem squareWords_homogeneous : IsHomogeneous (squareWords (m := m)) 2 := by
  intro w hw
  rw [squareWords, MonoidAlgebra.coeff_sum] at hw
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  rw [MonoidAlgebra.coeff_single] at hi
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi), FreeMonoid.length_mul,
    FreeMonoid.length_of]

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem squareWords_symbol_pow_ne_zero (hX : Submodule.span ℝ (Set.range X) = ⊤)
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
    exact LinearMap.ext fun Y =>
      LinearMap.mem_ker.mp (hker (show Y ∈ (⊤ : Submodule ℝ 𝔤) from trivial))
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ i : Fin m, ξ (X i) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
  rw [map_pow, hsym]
  exact pow_ne_zero _ (by exact_mod_cast hpos.ne')

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Every product of operators `D Y` is the image of a word combination when the `X i` span. -/
theorem exists_wordOperators_eq_prod (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (Ys : List 𝔤) : ∃ Q : R, wordOperators (E := E) (G := G) X D Q = (Ys.map D).prod := by
  have hone : ∀ Y : 𝔤, ∃ q : R, wordOperators (E := E) (G := G) X D q = D Y := by
    intro Y
    have hY : Y ∈ Submodule.span ℝ (Set.range X) := by rw [hX]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hY
    refine ⟨∑ i, (a i : ℂ) • MonoidAlgebra.single (FreeMonoid.of i) 1, ?_⟩
    rw [← ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, wordOperators, MonoidAlgebra.lift_single, one_smul,
      FreeMonoid.lift_eval_of, Complex.coe_smul]
  induction Ys with
  | nil => exact ⟨1, by rw [map_one, List.map_nil, List.prod_nil]⟩
  | cons Y Ys ih =>
    obtain ⟨q, hq⟩ := hone Y
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨q * Q, by rw [map_mul, hq, hQ, List.map_cons, List.prod_cons]⟩

/-- **Local word bounds.** Let the `X i` span the Lie algebra, let `D` act on `V` compatibly
with right derivatives through `e`, and let every `e v` be smooth. For a monic polynomial `p`
and a list `Ys` of directions there are a compact set `K` and a constant `C ≥ 0` such that, for
every `v` with `p(∑ D(X i)²) v = 0`, every `x` and every bound `M` of `|e v|` on `x K`,
`|e (D(Y₁) ⋯ D(Yₖ) v) (x)| ≤ C M`. -/
theorem exists_local_wordBound
    (hD : ∀ Y v x, groupDirectionalValue 𝓘(ℝ, E) Y (e v) x = e (D Y v) x)
    (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (he : ∀ v, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (e v))
    (p : Polynomial ℂ) (hp : p.Monic) (Ys : List 𝔤) :
    ∃ (K : Set G) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧ ∀ v : V,
      Polynomial.aeval (∑ i : Fin m, D (X i) ^ 2) p v = 0 →
      ∀ (x : G) (M : ℝ), (∀ g ∈ K, ‖e v (x * g)‖ ≤ M) →
        ‖e ((Ys.map D).prod v) x‖ ≤ C * M := by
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
  obtain ⟨Q, hQ⟩ := exists_wordOperators_eq_prod (E := E) (G := G) X D hX Ys
  obtain ⟨K, C, hK, hC, hbound⟩ := lieGroupEllipticInteriorEstimate E G m (2 * k) X
    Ptop Plow htop hlow
    (fun ξ hξ => squareWords_symbol_pow_ne_zero (E := E) (G := G) X hX hξ k) Q
  refine ⟨K, C, hK, hC, fun v hv x M hM => ?_⟩
  let ψ : G → ℂ := fun g => e v (x * g)
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ ψ := (he v).comp (contMDiff_const.mul contMDiff_id)
  have hkill (g : G) : lieWordAction (E := E) (H := G) X (Ptop + Plow) ψ g = 0 := by
    dsimp only [ψ]
    rw [lieWordAction_leftTranslation, wordOperators_pullback X D e hD,
      hsum, ← Polynomial.aeval_algHom_apply, wordOperators_squareWords, hv, map_zero]
    rfl
  have h := hbound ψ hψ hkill M hM
  dsimp only [ψ] at h
  rw [lieWordAction_leftTranslation, mul_one, wordOperators_pullback X D e hD, hQ] at h
  exact h

end Langlands.Geometry.Manifold.SquareSumWordBound
