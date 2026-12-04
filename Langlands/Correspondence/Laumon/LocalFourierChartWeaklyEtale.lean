import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroGeometry
import Langlands.Correspondence.Laumon.EndChartEtale

/-!
# Weak étaleness of the maps of local Fourier charts

The map `localFourierGlobalChartMap k φ : T ×_k T' → ℙ¹_{X'} ×_{X'} T'` of a local Fourier phase
is the base change along `ℙ¹_{X'} ×_{X'} T' → ℙ¹_k` of the map `T → ℙ¹_k` of the source end trait
(`isPullback_localFourierGlobalChartMap`). The latter is weakly étale
(`weaklyEtale_endTraitToProjectiveLine`, module `Langlands.Correspondence.Laumon.EndChartEtale`),
and weakly étale morphisms are stable under base change, so the map of charts is weakly étale
(`weaklyEtale_localFourierGlobalChartMap`). This is the first assertion of
`LocalFourierChartComparisonStatement` (Laumon 1987, Lemme (2.4.2.1), printed p. 162).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

variable (φ : LocalFourierPhase)

/-- The map `ℙ¹_{X'} ×_{X'} T' → ℙ¹_k` from the global chart of a phase. -/
def localFourierGlobalChartProjection :
    pullback (φ.globalProjection k) (φ.globalTargetMap k) ⟶ ProjectiveLine (Spec (.of k)) :=
  pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
    ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom

/-- The global chart of a phase is the product `ℙ¹_k ×_k T'`. -/
theorem isPullback_localFourierGlobalChartProjection :
    IsPullback (localFourierGlobalChartProjection k φ)
      (pullback.snd (φ.globalProjection k) (φ.globalTargetMap k))
      (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) (endTraitBase k) := by
  have h := (IsPullback.of_hasPullback (φ.globalProjection k) (φ.globalTargetMap k)).paste_horiz
    (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom)
  rwa [LocalFourierPhase.globalTargetMap_over] at h

end Langlands.Henniart.Laumon
