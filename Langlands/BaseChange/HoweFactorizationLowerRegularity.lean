import Langlands.BaseChange.CyclicInductionRankTransport
import Langlands.BaseChange.IntegralRestrictionMultiplication

/-! # Regularity of the lower Howe representative -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open JacquetLanglands
open scoped IntermediateField Matrix

universe u v w

/-- In every basis, multiplication by a separable primitive element is regular elliptic. -/
theorem isRegularElliptic_multiplicationMatrix_of_adjoin_eq_top {D : Type u} {K : Type v}
    [Field D] [Field K] [Algebra D K] [Algebra.IsSeparable D K] {n : ℕ}
    (B : Module.Basis (Fin n) D K) (y : Kˣ) (hy : D⟮(y : K)⟯ = ⊤) :
    IsRegularElliptic (multiplicationMatrix B y) := by
  let : FiniteDimensional D K := Module.Finite.of_basis B
  have hint := Algebra.IsSeparable.isIntegral D (y : K)
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hy
  have hgen : pb.gen = (y : K) := PowerBasis.ofAdjoinSimpleEqTop_gen hint hy
  have hpoly : (Algebra.leftMulMatrix B (y : K)).charpoly = minpoly D (y : K) := by
    rw [← hgen, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
      ← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply, charpoly_leftMulMatrix]
  change (Algebra.leftMulMatrix B (y : K)).charpoly.Separable ∧
    Irreducible (Algebra.leftMulMatrix B (y : K)).charpoly
  rw [hpoly]
  exact ⟨Algebra.IsSeparable.isSeparable D (y : K), minpoly.irreducible hint⟩

/-- If `δ * y` generates `K` over `F` and `δ` lies in `D`, then `y`
generates `K` over `D`. Its multiplication matrix in the restricted
tower coordinates is regular elliptic. -/
def HoweFactorizationLowerRegularityStatement : Prop :=
  ∀ (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    (D : IntermediateField F K) [Algebra.IsSeparable D K] (δ y : Kˣ),
    (δ : K) ∈ D → F⟮((δ : K) * (y : K))⟯ = ⊤ →
    D⟮(y : K)⟯ = ⊤ ∧
    ∀ (M : Type w) [Field M] [Algebra D M] [Algebra M K] [IsScalarTower D M K]
      {r m t : ℕ} (ht : t = m * r) (B : Module.Basis (Fin r) D M)
      (B' : Module.Basis (Fin m) M K),
      IsRegularElliptic (restrictionEmbeddingAtRank B ht (multiplicationMatrix B' y))

theorem howeFactorizationLowerRegularity : HoweFactorizationLowerRegularityStatement.{u,v,w} := by
  intro F K _ _ _ D _ δ y hδ hγ
  have hy : D⟮(y : K)⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    have hmem : (δ : K) * (y : K) ∈ D⟮(y : K)⟯ :=
      mul_mem (D⟮(y : K)⟯.algebraMap_mem ⟨δ, hδ⟩)
        (IntermediateField.mem_adjoin_simple_self D (y : K))
    have hle : F⟮((δ : K) * (y : K))⟯ ≤ D⟮(y : K)⟯.restrictScalars F :=
      IntermediateField.adjoin_simple_le_iff.mpr hmem
    rw [hγ] at hle
    exact top_unique hle
  refine ⟨hy, ?_⟩
  intro M _ _ _ _ r m t ht B B'
  subst t
  rw [restrictionEmbeddingAtRank_refl, restrictionEmbedding_eq_multiplicationMatrix]
  exact isRegularElliptic_multiplicationMatrix_of_adjoin_eq_top _ y hy

end Langlands.BaseChange
