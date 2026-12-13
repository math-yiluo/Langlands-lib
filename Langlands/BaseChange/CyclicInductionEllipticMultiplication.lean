import Langlands.BaseChange.CyclicInductionEllipticity
import Langlands.BaseChange.CyclicInductionGaloisConjugacy
import Langlands.BaseChange.IntegralRestrictionMultiplication

/-! # Multiplication coordinates for regular elliptic restriction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open JacquetLanglands IntermediateField
open scoped IntermediateField

universe u v w

/-- Irreducibility of the characteristic polynomial forces multiplication
by a primitive element. -/
theorem adjoin_eq_top_of_irreducible_multiplicationMatrix {F : Type u} {K : Type w}
    [Field F] [Field K] [Algebra F K] {N : ℕ} (b : Module.Basis (Fin N) F K) (z : Kˣ)
    (hirr : Irreducible (multiplicationMatrix b z).val.charpoly) : F⟮(z : K)⟯ = ⊤ := by
  let : FiniteDimensional F K := Module.Finite.of_basis b
  have hint : IsIntegral F (z : K) := Algebra.IsIntegral.isIntegral _
  have hdvd : minpoly F (z : K) ∣ (multiplicationMatrix b z).val.charpoly := by
    change minpoly F (z : K) ∣ (Algebra.leftMulMatrix b (z : K)).charpoly
    apply minpoly.dvd
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have heq := Polynomial.eq_of_monic_of_associated (minpoly.monic hint) (Matrix.charpoly_monic _)
    ((minpoly.irreducible hint).associated_of_dvd hirr hdvd)
  refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
  rw [IntermediateField.adjoin.finrank hint, heq, Matrix.charpoly_natDegree_eq_dim,
    IntermediateField.finrank_top', Module.finrank_eq_card_basis b]

/-- A regular elliptic restriction is represented over the inducing field by
multiplication by a generator of a field extension of the base. -/
def CyclicInductionEllipticMultiplicationStatement : Prop :=
  ∀ (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    {r m : ℕ} (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ r →
    ∀ (b : Module.Basis (Fin r) F E) (γ : GeneralLinear (m + 1) E),
    IsRegularElliptic (restrictionEmbedding b (m + 1) γ) →
    ∃ (K : Type v) (_ : Field K) (_ : Algebra E K) (_ : Algebra F K) (_ : IsScalarTower F E K)
      (_ : FiniteDimensional E K) (z : Kˣ),
      Module.finrank E K = m + 1 ∧ F⟮(z : K)⟯ = ⊤ ∧
      ∀ B : Module.Basis (Fin (m + 1)) E K, ∃ g : GeneralLinear (m + 1) E,
        multiplicationMatrix B z = g⁻¹ * γ * g

set_option maxHeartbeats 800000 in
theorem cyclicInductionEllipticMultiplication : CyclicInductionEllipticMultiplicationStatement.{u,v} := by
  classical
  intro F E _ _ _ r m σ hσ b γ hreg
  have hγ := (isRegularElliptic_restrictionEmbedding_iff hσ b hreg.1).mp hreg
  let f := γ.val.charpoly
  have hf : f.Monic := Matrix.charpoly_monic _
  let : Fact (Irreducible f) := ⟨hγ.2⟩
  let K := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let : FiniteDimensional E K := Module.Finite.of_basis pb.basis
  have hm : Module.finrank E K = m + 1 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hn : AdjoinRoot.root f ≠ 0 := by
    intro h
    apply γ.ne_zero
    rw [← charpolyRootEvaluation_root γ.val, h, map_zero]
  let z : Kˣ := Units.mk0 _ hn
  have hc (B : Module.Basis (Fin (m + 1)) E K) : ∃ g : GeneralLinear (m + 1) E,
      multiplicationMatrix B z = g⁻¹ * γ * g := by
    have hchar : (multiplicationMatrix B z).val.charpoly = γ.val.charpoly := by
      change (Algebra.leftMulMatrix B pb.gen).charpoly = f
      rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
        ← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply,
        charpoly_leftMulMatrix]
      exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hf
    obtain ⟨g, hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable γ.val _ hγ.1 hchar
    refine ⟨g⁻¹, ?_⟩
    rw [inv_inv]
    exact Units.ext hg.symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, z, hm, ?_, hc⟩
  let B := (Module.finBasis E K).reindex (finCongr hm)
  obtain ⟨g, hg⟩ := hc B
  apply adjoin_eq_top_of_irreducible_multiplicationMatrix (restrictionTowerBasis b B)
  rw [← restrictionEmbedding_eq_multiplicationMatrix, hg, map_mul, map_mul, map_inv, charpoly_glConj]
  exact hreg.2

end Langlands.BaseChange
