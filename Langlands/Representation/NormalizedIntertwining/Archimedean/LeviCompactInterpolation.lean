import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockCompactInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor
import Mathlib.MeasureTheory.Integral.Pi

/-! # Product compact tests of Levi coefficient functions -/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.CompactRepresentativeWeights
open BlockUniformGrowth FiniteVectors LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R

/-- The product of the unitary matrix groups of the diagonal blocks. -/
abbrev LeviUnitary (F : Type) [RCLike F] (B : BlockShape N) :=
  ∀ i : Fin B.length, Matrix.unitaryGroup (Fin (B.size i)) F

/-- Embed the product of the unitary matrix groups into the Levi. -/
def unitaryLevi (q : LeviUnitary F B) : B.Levi F := fun i => Unitary.toUnits (q i)

theorem continuous_unitaryLevi : Continuous (unitaryLevi : LeviUnitary F B → B.Levi F) :=
  continuous_pi fun i => continuous_unitary_toUnits.comp (continuous_apply i)

/-- The product of continuous block weights on the compact Levi. -/
def compactProductWeight (c : ∀ i : Fin B.length, C(K[B.size i, F], ℂ)) :
    C(LeviUnitary F B, ℂ) :=
  ⟨fun q => ∏ i, c i (q i), continuous_finsetProd _ fun i _ =>
    (c i).continuous.comp (continuous_apply i)⟩

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]

/-- The weighted compact integral of a left and right translate of a Levi function. -/
def leviCompactTest (ν : ∀ i : Fin B.length, Measure (K[B.size i, F]))
    (c : ∀ i : Fin B.length, C(K[B.size i, F], ℂ)) (φ : B.Levi F → ℂ) (a b : B.Levi F) : ℂ :=
  ∫ q, compactProductWeight c q * φ (a * unitaryLevi q * b) ∂(Measure.pi ν)

section Block

variable {n : ℕ}

/-- For a fixed weight, the compact averages of right translates in the original block
are recovered from finitely many compact averages in a second realization. -/
def Block.CompactTestExpansion (π : Block F n) (ν : Measure (K[n, F])) (c : C(K[n, F], ℂ))
    (L : (GL n F → ℂ) →ₗ[ℂ] (GL n F → ℂ)) {r : ℕ} (p : Fin r → GL n F) (b : Fin r → ℂ) :
    Prop :=
  ∀ v ∈ π.KFinite, ∀ a : GL n F,
    (∫ q, c q * v (Unitary.toUnits q * a) ∂ν) =
      ∑ j : Fin r, b j * ∫ q, c q * L v (p j * Unitary.toUnits q * a) ∂ν

theorem Block.exists_compactTestExpansion (π : Block F n) (hπ : π.IsIrreducibleAdmissible)
    (ν : Measure (K[n, F])) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (c : C(K[n, F], ℂ)) (hc : IsFiniteVector leftRegular c)
    (E₀ : π.KFinite →ₗ[ℂ] (GL n F → ℂ)) (h₀ : Function.Injective E₀)
    (h₀s : ∀ v, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (E₀ v))
    (h₀D : ∀ X v, E₀ (blockDerivative π X v) = rightDerivative (matrixModel F n) X (E₀ v))
    (h₀K : ∀ k v m, E₀ (π.gkRep k v) m = E₀ v (m * Unitary.toUnits k))
    (L : (GL n F → ℂ) →ₗ[ℂ] (GL n F → ℂ)) (hL : ∀ v : π.KFinite, L v.1 = E₀ v) :
    ∃ (r : ℕ) (p : Fin r → GL n F) (b : Fin r → ℂ), π.CompactTestExpansion ν c L p b := by
  obtain ⟨r, p, b, hb⟩ := π.exists_finiteCompactInterpolation ν hπ c hc E₀ h₀ h₀s h₀D h₀K
  refine ⟨r, p, fun j => (b j).1 1, fun v hv a => ?_⟩
  have hK (k : K[n, F]) (u : π.KFinite) (m : GL n F) :
      (π.gkRep k u).1 m = u.1 (m * Unitary.toUnits k) := rfl
  have h := congrFun (hb π.KFinite.subtype (fun u => π.smooth _ u.2.1)
    (blockDerivative_apply_coe π) hK ⟨v, hv⟩ 1) a
  simpa only [compactWeightedTranslate, Submodule.subtype_apply, one_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ← hL] using h

end Block

section Product

variable (ν : ∀ i : Fin B.length, Measure (K[B.size i, F])) [∀ i, IsFiniteMeasure (ν i)]
  (c : ∀ i : Fin B.length, C(K[B.size i, F], ℂ))

private theorem integrable_compactTestIntegrand {φ : B.Levi F → ℂ} (hφ : Continuous φ)
    (a b : B.Levi F) :
    Integrable (fun q => compactProductWeight c q * φ (a * unitaryLevi q * b)) (Measure.pi ν) := by
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ => compactSpace_unitaryMatrices
  have hg : Continuous fun q : LeviUnitary F B => compactProductWeight c q * φ (a * unitaryLevi q * b) :=
    (compactProductWeight c).continuous.mul
      (hφ.comp ((continuous_const.mul continuous_unitaryLevi).mul continuous_const))
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem leviCompactTest_prodFun
    (v : ∀ i : Fin B.length, GL (B.size i) F → ℂ) (a b : B.Levi F) :
    leviCompactTest ν c (prodFun v) a b =
      ∏ i, ∫ q, c i q * v i (a i * Unitary.toUnits q * b i) ∂(ν i) := by
  change (∫ q, (∏ i, c i (q i)) * ∏ i, v i (a i * Unitary.toUnits (q i) * b i)
    ∂(Measure.pi ν)) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod
    (fun i q => c i q * v i (a i * Unitary.toUnits q * b i)) (μ := ν)

/-- The product compact test of a right translate of a Levi tensor is a finite linear
combination of product tests in the second realization of the blocks. -/
theorem leviCompactTest_eq_sum (π : Blocks F B)
    (L : ∀ i : Fin B.length, (GL (B.size i) F → ℂ) →ₗ[ℂ] (GL (B.size i) F → ℂ))
    (hL : ∀ i v, v ∈ (π i).KFinite → Continuous (L i v))
    {r : Fin B.length → ℕ} (p : ∀ i, Fin (r i) → GL (B.size i) F)
    (b : ∀ i, Fin (r i) → ℂ)
    (hblock : ∀ i, (π i).CompactTestExpansion (ν i) (c i) (L i) (p i) (b i))
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan (fun i => (π i).KFinite)) (a : B.Levi F) :
    leviCompactTest ν c φ 1 a =
      ∑ j : (∀ i, Fin (r i)), (∏ i, b i (j i)) *
        leviCompactTest ν c (tensorOp L φ) (fun i => p i (j i)) a := by
  classical
  let P (v : B.Levi F → ℂ) := Continuous v ∧ Continuous (tensorOp L v) ∧
    leviCompactTest ν c v 1 a =
      ∑ j : (∀ i, Fin (r i)), (∏ i, b i (j i)) *
        leviCompactTest ν c (tensorOp L v) (fun i => p i (j i)) a
  have hP : P φ := by
    refine leviSpan_induction (p := P) (fun v hv => ?_) ?_ (fun u v hu hv => ?_)
      (fun z v hv => ?_) hφ
    · refine ⟨continuous_finsetProd _ (fun i _ =>
        ((π i).smooth _ (hv i).1).continuous.comp (continuous_apply i)), ?_, ?_⟩
      · rw [tensorOp_prodFun]
        exact continuous_finsetProd _ fun i _ => (hL i _ (hv i)).comp (continuous_apply i)
      · simp only [tensorOp_prodFun, leviCompactTest_prodFun, Pi.one_apply, one_mul]
        calc
          _ = ∏ i, ∑ j : Fin (r i), b i j *
              ∫ q, c i q * L i (v i) (p i j * Unitary.toUnits q * a i) ∂(ν i) :=
            Finset.prod_congr rfl fun i _ => hblock i _ (hv i) (a i)
          _ = _ := by rw [Fintype.prod_sum]; simp only [Finset.prod_mul_distrib]
    · refine ⟨continuous_const, ?_, ?_⟩
      · rw [map_zero]
        exact continuous_const
      · simp [leviCompactTest]
    · obtain ⟨hu₁, hu₂, hu⟩ := hu
      obtain ⟨hv₁, hv₂, hv⟩ := hv
      have htest {f g : B.Levi F → ℂ} (hf : Continuous f) (hg : Continuous g) (m : B.Levi F) :
          leviCompactTest ν c (f + g) m a = leviCompactTest ν c f m a + leviCompactTest ν c g m a := by
        simp only [leviCompactTest, Pi.add_apply, mul_add]
        exact integral_add (integrable_compactTestIntegrand ν c hf m a)
          (integrable_compactTestIntegrand ν c hg m a)
      refine ⟨hu₁.add hv₁, by simpa only [map_add] using hu₂.add hv₂, ?_⟩
      simp only [map_add, htest hu₁ hv₁, htest hu₂ hv₂, hu, hv, mul_add, Finset.sum_add_distrib]
    · obtain ⟨hv₁, hv₂, hv⟩ := hv
      have htest (f : B.Levi F → ℂ) (m : B.Levi F) :
          leviCompactTest ν c (z • f) m a = z * leviCompactTest ν c f m a := by
        simp only [leviCompactTest, Pi.smul_apply, smul_eq_mul, mul_left_comm (compactProductWeight c _),
          integral_const_mul]
      refine ⟨hv₁.const_smul z, by simpa only [map_smul] using hv₂.const_smul z, ?_⟩
      simp only [map_smul, htest, hv, Finset.mul_sum, mul_left_comm z]
  exact hP.2.2

end Product

end Langlands.NormalizedIntertwining.Archimedean
