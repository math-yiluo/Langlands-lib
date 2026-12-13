import Langlands.BaseChange.Unitary.UnramifiedSimpleScalar
import Langlands.BaseChange.Unitary.UnramifiedScalarConjugation
import Langlands.BaseChange.Unitary.UnramifiedSimpleReflectionsProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellGeometryProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellIntegralProof
import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamberProof
import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoidReductionProof
import Langlands.BaseChange.Unitary.UnramifiedIntertwiningGroupoidProof

/-! # The unramified rank-one scalar test -/

noncomputable section
namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

section Reduction

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Conjugate to a simple reflection, then evaluate on the nonidentity cell. -/
theorem unramifiedUniformRankOneScalarTest_of_groupoid
    (hG : UnramifiedIntertwiningGroupoid R M D) :
    UnramifiedUniformRankOneScalarTest R M D := by
  intro χ hχ i hs A hA
  obtain ⟨hinv, -, hconj⟩ := unramifiedSimpleReflections R M D
  obtain ⟨j, hj, w, hr, hc, he⟩ := hconj i
  obtain ⟨ψ, hw⟩ := exists_weyl_translate R χ w
  have hψ : ψ.IsUnitary := by
    intro t
    rw [hw]
    exact hχ _
  have ht := stabilizer_conjugate hw hs he
  have hI := unramifiedBorelIwasawaDecomposition M
  have hN := unramifiedUniformSelfIntertwinerExistence_of_groupoid hI
    (unramifiedHyperspecialChamber R M D) hG
  obtain ⟨C, hC, -⟩ := hN ψ hψ _ ht
  have hk := (unramifiedRelativeWeylReflections R M D).2.2 w j i (.inl hr)
  have hg := unramifiedSimpleCellGeometry R M D
  have hcell := unramifiedSimpleCellIntegral R M D
  exact (normalized_scalar_conjugate hI hG hw hχ hψ hs he hA.1 hC.1).trans
    ((simple_normalized_scalar_iff hg hcell hψ hj (hinv j hj) hC.1).trans
      (rankOneScalar_translate hw hk hc))

end Reduction

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B}

/-- A uniformly normalized reflection intertwiner is scalar exactly when its
rank-one parameter satisfies `RankOneScalar`. -/
theorem unramifiedUniformRankOneScalarTest (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) :
    UnramifiedUniformRankOneScalarTest R M D :=
  unramifiedUniformRankOneScalarTest_of_groupoid (unramifiedIntertwiningGroupoid R M D)

end Langlands.BaseChange.Unitary.PrincipalSeries
