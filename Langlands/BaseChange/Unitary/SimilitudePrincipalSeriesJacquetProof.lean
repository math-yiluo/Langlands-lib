import Langlands.BaseChange.Unitary.SimilitudeJacquet
import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries

/-!
# Proof of `UnramifiedSimilitudePrincipalSeriesJacquet`

The Jacquet statement holds for the principal-series Borel data of every similitude model over
a topological ring in which `2` is a unit, and of each of its standard Levi subgroups
(`SimilitudeModel.principalSeriesBorel_jacquetStatement`,
`SimilitudeModel.standardLeviPrincipalSeriesBorel_jacquetStatement`). Over the base field `F`
and over the étale algebra `L` of an unramified similitude datum, `2` is a unit because `F`
has characteristic zero.
-/

namespace Langlands.BaseChange.Unitary

/-- **Jacquet modules of unramified principal series of unitary similitude groups**, over the
base and the unramified extension and for all standard Levi subgroups. -/
theorem unramifiedSimilitudePrincipalSeriesJacquet {F : Type*} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum F n) : UnramifiedSimilitudePrincipalSeriesJacquet D := by
  have h2 : IsUnit (2 : F) := (two_ne_zero (α := F)).isUnit
  have h2L : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  exact ⟨D.base.principalSeriesBorel_jacquetStatement h2,
    D.upper.principalSeriesBorel_jacquetStatement h2L,
    fun P => D.base.standardLeviPrincipalSeriesBorel_jacquetStatement h2 P,
    fun P => D.upper.standardLeviPrincipalSeriesBorel_jacquetStatement h2L P⟩

end Langlands.BaseChange.Unitary
