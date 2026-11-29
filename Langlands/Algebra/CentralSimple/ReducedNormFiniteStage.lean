import Langlands.Algebra.CentralSimple.FiniteStage
import Langlands.Algebra.ReducedNormScalarExtension

/-! # Reduced norms from finite intermediate fields -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.CentralSimple

/-- An algebra equivalence preserves reduced norm on elements of the two algebras. -/
theorem reducedNorm_one_tmul_algEquiv {K : Type u} [Field K] {A B : CSA.{u, u} K}
    (e : A ≃ₐ[K] B) (a : A) :
    reducedNorm K B K (1 ⊗ₜ[K] e a) = reducedNorm K A K (1 ⊗ₜ[K] a) := by
  let L := AlgebraicClosure K
  let f := Algebra.ofId K L
  let chart := algebraicClosureChart K B
  let chart' := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).trans chart
  apply (algebraMap K L).injective
  change f _ = f _
  rw [← reducedNorm_naturality K B f, ← reducedNorm_naturality K A f]
  simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [reducedNorm_eq_chart_det K B chart, reducedNorm_eq_chart_det_fintype K A chart']
  rfl

/-- Surjectivity at finite stages of the same reduced degree gives surjectivity over
an algebraic extension. -/
theorem reducedNormUnits_surjective_of_finite_stages
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (A : CSA.{u, u} K)
    (h : ∀ (F : IntermediateField k K), FiniteDimensional k F →
      ∀ (B : CSA.{u, u} F), reducedDegree F B = reducedDegree K A →
        Function.Surjective (reducedNormUnits F B F)) :
    Function.Surjective (reducedNormUnits K A K) := by
  intro a
  obtain ⟨F, hF, hmem, B, ⟨e⟩⟩ := exists_finite_stage (k := k) A {(a : K)}
  have hdeg : reducedDegree F B = reducedDegree K A := by
    rw [← reducedDegree_baseChange F B K]
    exact congrArg Nat.sqrt e.toLinearEquiv.finrank_eq
  let a₀ : F := ⟨(a : K), hmem _ (Finset.mem_singleton_self _)⟩
  let aF : Fˣ := Units.mk0 a₀ (fun he => a.ne_zero (congrArg Subtype.val he))
  obtain ⟨b, hb⟩ := h F hF B hdeg aF
  let b₀ := Algebra.TensorProduct.lid F B (b : F ⊗[F] B)
  let y : K ⊗[K] A := 1 ⊗ₜ[K] e (1 ⊗ₜ[F] b₀)
  have hb₀ : (1 : F) ⊗ₜ[F] b₀ = (b : F ⊗[F] B) :=
    (Algebra.TensorProduct.lid F B).symm_apply_apply _
  have hbK : Algebra.TensorProduct.map (Algebra.ofId F K) (AlgHom.id F B) (b : F ⊗[F] B) =
      (1 : K) ⊗ₜ[F] b₀ := by
    rw [← hb₀, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have hy : reducedNorm K A K y = (a : K) := by
    calc
      reducedNorm K A K y =
          reducedNorm K (Langlands.Brauer.baseChange K B) K (1 ⊗ₜ[K] (1 ⊗ₜ[F] b₀)) :=
        reducedNorm_one_tmul_algEquiv (A := Langlands.Brauer.baseChange K B) (B := A)
          e (1 ⊗ₜ[F] b₀)
      _ = reducedNorm F B K (1 ⊗ₜ[F] b₀) := reducedNorm_baseChange B K _
      _ = (a : K) := by
        rw [← hbK, reducedNorm_naturality]
        exact congrArg (fun z : Fˣ => (z : K)) hb
  have hu := (isUnit_iff_reducedNorm_ne_zero A K y).mpr (hy ▸ a.ne_zero)
  exact ⟨hu.unit, Units.ext hy⟩

end Langlands.CentralSimple
