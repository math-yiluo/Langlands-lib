import Langlands.Representation.RealReductive.ComplexGroupInfinitesimalCharacter
import Langlands.Representation.Archimedean.LowerVermaPBW
import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter

/-!
# The centre of `U(𝔤𝔩_n(ℂ))` under `X ↦ -K Xᵀ K`

For a matrix `K` with `K² = 1`, the Lie algebra automorphism `ψ_K(X) = -K Xᵀ K` of
`𝔤𝔩_n(ℂ)` maps the centre of `U(𝔤𝔩_n(ℂ))` to itself, and the upper highest-weight character of
`μ` composed with it is the upper highest-weight character of `-w₀μ`
(`upperCharacter_twist`).
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.Algebra
open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

variable (n) in
/-- `X ↦ -Xᵀ`. -/
def negTransposeLie : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ where
  toFun X := -X.transpose
  map_add' X Y := by rw [Matrix.transpose_add, neg_add]
  map_smul' c X := by rw [Matrix.transpose_smul, smul_neg]; rfl
  map_lie' {X Y} := by
    rw [Ring.lie_def, Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul]
    noncomm_ring

/-- Conjugation by a matrix `K` with `K² = 1`. -/
def conjLie (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
  ComplexGenericLarge.conjLieB ⟨K, K, hK, hK⟩

theorem conjLie_apply (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1) (X) :
    conjLie K hK X = K * X * K :=
  rfl

/-- `ψ_K(X) = -K Xᵀ K`. -/
def twistLie (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
  (conjLie K hK).comp (negTransposeLie n)

theorem twistLie_apply (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1) (X) :
    twistLie K hK X = -(K * X.transpose * K) := by
  change K * (-X.transpose) * K = _
  rw [mul_neg, neg_mul]

theorem envMap_mem_center_of_bijective (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆
    Matrix (Fin n) (Fin n) ℂ) (hψ : Function.Surjective ψ) (z : VermaGL.center n) :
    LieEnvelopingEquiv.map ψ (z : VermaGL.glU n) ∈ VermaGL.center n := by
  refine Kostant.mem_center_of_commute ℂ _ fun Y => ?_
  obtain ⟨X, rfl⟩ := hψ Y
  rw [← LieEnvelopingEquiv.map_generator, ← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.mp z.2]

/-- The image of a central element under `ψ`. -/
def envCenter (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
    (hψ : Function.Surjective ψ) (z : VermaGL.center n) : VermaGL.center n :=
  ⟨LieEnvelopingEquiv.map ψ (z : VermaGL.glU n), envMap_mem_center_of_bijective ψ hψ z⟩

/-- **The dual character.** `χ_μ ∘ U(-ᵀ) = χ_{-w₀μ}` on the centre. -/
theorem upperCharacter_negTranspose (μ : Fin n → ℂ) (hψ : Function.Surjective (negTransposeLie n))
    (z : VermaGL.center n) :
    VermaShifted.upperCharacter n μ (envCenter (negTransposeLie n) hψ z) =
      VermaShifted.upperCharacter n (fun i => -μ i.rev) z := by
  set A := VermaShifted.upperAction n μ
  set v := VermaGL.gen n (fun i => μ i.rev)
  have hv0 : v ≠ 0 := VermaPBW.gen_ne_zero n _
  let A' := A.comp (LieEnvelopingEquiv.map (negTransposeLie n))
  have hA'u : ∀ p q : Fin n, A' (VermaGL.unitU n p q) = -A (VermaGL.unitU n q p) := by
    intro p q
    change A (LieEnvelopingEquiv.map (negTransposeLie n)
      (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single p q 1))) = _
    rw [LieEnvelopingEquiv.map_generator]
    change A (UniversalEnvelopingAlgebra.ι ℂ (-(Matrix.single p q (1 : ℂ)).transpose)) = _
    rw [Matrix.transpose_single, map_neg, map_neg]
  have h1 := VermaShifted.character_action n (fun p => -μ p) A' v
    (fun p q hqp => by
      rw [hA'u, LinearMap.neg_apply, VermaShifted.upperAction_unitU_of_lt n μ hqp, neg_zero])
    (fun p => by
      rw [hA'u, LinearMap.neg_apply, VermaShifted.upperAction_unitU_diag, neg_smul]) z
  have h2 := VermaShifted.upperCharacter_action n μ A v
    (fun p q hpq => VermaShifted.upperAction_unitU_of_lt n μ hpq)
    (fun p => VermaShifted.upperAction_unitU_diag n μ p) (envCenter (negTransposeLie n) hψ z)
  change A (LieEnvelopingEquiv.map (negTransposeLie n) (z : VermaGL.glU n)) v = _ at h1
  change A (LieEnvelopingEquiv.map (negTransposeLie n) (z : VermaGL.glU n)) v = _ at h2
  rw [h2] at h1
  rw [smul_left_injective ℂ hv0 h1]
  simp only [VermaShifted.upperCharacter, Fin.rev_rev]

/-- **Conjugation by an involutive matrix fixes the centre.** -/
theorem envMap_conjLie (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1) (z : VermaGL.center n) :
    LieEnvelopingEquiv.map (conjLie K hK) (z : VermaGL.glU n) = z := by
  have he : ((2 : ℂ)⁻¹ • (1 - K)) * ((2 : ℂ)⁻¹ • (1 - K)) = (2 : ℂ)⁻¹ • (1 - K) := by
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hK]
    rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - K - (K - 1) = (2 : ℂ) • (1 - K) by
      rw [two_smul]; abel]
    rw [smul_smul]
    norm_num
  have h := ComplexGenericLarge.envMap_conjLieB_idempotent he (c := -1) (by norm_num)
    ⟨K, K, hK, hK⟩ (by
      change K = 1 + ((-1 : ℂ) - 1) • ((2 : ℂ)⁻¹ • (1 - K))
      rw [smul_smul]
      norm_num) z.2
  exact h

/-- **The twisted character.** For `K² = 1`, `χ_μ ∘ U(ψ_K) = χ_{-w₀μ}` on the centre. -/
theorem upperCharacter_twist (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1)
    (hψ : Function.Surjective (twistLie K hK)) (μ : Fin n → ℂ) (z : VermaGL.center n) :
    VermaShifted.upperCharacter n μ (envCenter (twistLie K hK) hψ z) =
      VermaShifted.upperCharacter n (fun i => -μ i.rev) z := by
  have hneg : Function.Surjective (negTransposeLie n) := fun Y =>
    ⟨-Y.transpose, by change -(-Y.transpose).transpose = Y; simp⟩
  have heq : envCenter (twistLie K hK) hψ z = envCenter (negTransposeLie n) hneg z := by
    apply Subtype.ext
    change LieEnvelopingEquiv.map ((conjLie K hK).comp (negTransposeLie n)) (z : VermaGL.glU n) =
      LieEnvelopingEquiv.map (negTransposeLie n) (z : VermaGL.glU n)
    rw [← ProductLieEnveloping.map_comp]
    exact envMap_conjLie K hK (envCenter (negTransposeLie n) hneg z)
  rw [heq, upperCharacter_negTranspose μ hneg z]

end Langlands.RealReductive.ComplexGroupGK
