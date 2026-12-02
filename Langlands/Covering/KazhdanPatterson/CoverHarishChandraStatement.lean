import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.AllField.Representation.CuspidalSupport.DeterminantUnit
import Langlands.Representation.CompactCoefficient.Classes

/-!
# Harish-Chandra's compactness theorem on covered standard Levis of `GL_r`

The subgroup `H̃_K` of a covered standard Levi `M̃_K` of a cover of `GL_r(F)` on which every
block determinant is a unit, and the statement that a cuspidal smooth representation of `M̃_K`
has compactly supported smooth-dual matrix coefficients on `H̃_K` (Harish-Chandra; for central
extensions Kaplan–Szpruch 2023, p. 4368).
-/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

section DeterminantUnit

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The subgroup `H̃_K` of the covered standard Levi `M̃_K`: the elements whose image in
`M_K = ∏ᵢ GL_{bᵢ}(F)` has every block determinant of normalized absolute value `1`. It is the
preimage of the subgroup `M_K⁰` of Bernstein–Zelevinsky (1976, 3.20) and Renard (V.2.3). -/
noncomputable def kpLeviDeterminantUnit (K : Finset (Fin (r - 1))) :
    Subgroup (kpStandardLevi σ K) :=
  (AllField.CuspidalSupport.determinantUnitSubgroup (LocalFieldData.ofInstances F)
    (kpRootShape r K)).comap (coveredLeviBlockProjection (kpRootShape r K) σ)

theorem mem_kpLeviDeterminantUnit (K : Finset (Fin (r - 1))) (x : kpStandardLevi σ K) :
    x ∈ kpLeviDeterminantUnit σ K ↔
      coveredLeviBlockProjection (kpRootShape r K) σ x ∈
        AllField.CuspidalSupport.determinantUnitSubgroup (LocalFieldData.ofInstances F)
          (kpRootShape r K) :=
  Iff.rfl

end DeterminantUnit

/-- Harish-Chandra's theorem, forward direction, for the covered standard Levis `M̃_K` of a
cover of `GL_r(F)`: every smooth representation `τ` of `M̃_K` whose normalized Jacquet modules
along all proper standard parabolics of `M̃_K` vanish has compactly supported matrix
coefficients `h ↦ ℓ(τ(h) v)` on `H̃_K = kpLeviDeterminantUnit σ K`, for every vector `v` and
every smooth vector `ℓ` of the dual of the restriction of `τ` to `H̃_K`. -/
def KPLeviHarishChandraForwardStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (K : Finset (Fin (r - 1))) (τ : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K)),
      IsKPStandardCuspidal σ D hn K τ →
      HasCompactSmoothDualCoefficients
        (SmoothRep.restrictSubgroup (kpLeviDeterminantUnit σ K) τ).representation

end Langlands.KazhdanPatterson
