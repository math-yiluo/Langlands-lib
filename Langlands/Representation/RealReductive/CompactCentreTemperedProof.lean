import Langlands.Representation.RealReductive.CompactCentreTempered
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-!
# Proof of `CompactCentreTemperedStatement`

For a linear real reductive group `R` of inner type and `R₀ = R.zeroReductive hR`, restriction
`π ↦ π.restrict R.zeroGroup` preserves and reflects unitarity on `⁰G`, temperedness and
discrete series. Three facts give this:

* `⁰(⁰G) = ⁰G` (`zeroGroup_zeroReductive`), so unitarity on `R₀.zeroGroup` is unitarity on
  `⁰G`;
* `R₀.maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup` and `K ≤ ⁰G`, so the
  `K`-finite vectors of `π` and of `π|⁰G` coincide (`mem_kFiniteVectors_restrict_iff`);
* the inclusion `R₀.zeroGroup → ⁰G` is a measurable embedding, so a coefficient lies in
  `L^p(μ₀.map Subtype.val)` exactly when its pull-back lies in `L^p(μ₀)`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType) (π : HilbertRepresentation.{v, w} G)

/-- **Unitarity on `⁰G` under restriction**: `π|⁰G` is unitary on `R₀.zeroGroup` exactly when
`π` is unitary on `⁰G`, since `R₀.zeroGroup` is all of `⁰G`. -/
theorem isUnitaryOnZeroGroup_restrict_iff :
    IsUnitaryOnZeroGroup (R.zeroReductive hR) (π.restrict R.zeroGroup) ↔
      IsUnitaryOnZeroGroup R π :=
  ⟨fun h g x y => h ⟨g, R.mem_zeroGroup_zeroReductive hR g⟩ x y,
    fun h g x y => h (g : R.zeroGroup) x y⟩

/-- **`K`-finite vectors under restriction**: a vector is `R₀.maximalCompact`-finite for
`π|⁰G` exactly when it is `R.maximalCompact`-finite for `π`. The two families of translates
`π(k) v` coincide, since `R₀.maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup` and
`R.maximalCompact ≤ R.zeroGroup`. -/
theorem mem_kFiniteVectors_restrict_iff (v : π.Space) :
    v ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation (π.restrict R.zeroGroup).action)
        (R.zeroReductive hR).maximalCompact ↔
      v ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact := by
  have hrange : (Set.range fun k : (R.zeroReductive hR).maximalCompact =>
        Langlands.Archimedean.linearRepresentation (π.restrict R.zeroGroup).action
          (k : R.zeroGroup) v) =
      Set.range fun k : R.maximalCompact =>
        Langlands.Archimedean.linearRepresentation π.action (k : G) v := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hk : ((k : R.zeroGroup) : G) ∈ R.maximalCompact := by
        have h : (k : R.zeroGroup) ∈ R.maximalCompact.subgroupOf R.zeroGroup := by
          rw [← R.zeroReductive_maximalCompact hR]
          exact k.property
        exact Subgroup.mem_subgroupOf.mp h
      exact ⟨⟨_, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      have hk : (⟨k, R.maximalCompact_le_zeroGroup k.property⟩ : R.zeroGroup) ∈
          (R.zeroReductive hR).maximalCompact := by
        rw [R.zeroReductive_maximalCompact hR, Subgroup.mem_subgroupOf]
        exact k.property
      exact ⟨⟨_, hk⟩, rfl⟩
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : (R.zeroReductive hR).maximalCompact =>
      Langlands.Archimedean.linearRepresentation (π.restrict R.zeroGroup).action
        (k : R.zeroGroup) v)) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      Langlands.Archimedean.linearRepresentation π.action (k : G) v))
  rw [hrange]
  exact Iff.rfl

/-- **`L^p` coefficients under restriction**: for a measure `μ₀` on `R₀.zeroGroup`, `π|⁰G` has
`L^p(μ₀)` coefficients exactly when `π` has `L^p(μ₀.map Subtype.val)` coefficients. The
`K`-finite vectors agree (`mem_kFiniteVectors_restrict_iff`), and the inclusion
`R₀.zeroGroup → ⁰G` is a measurable embedding. -/
theorem hasLpCoefficients_restrict_iff [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace (R.zeroReductive hR).zeroGroup]
    [BorelSpace (R.zeroReductive hR).zeroGroup]
    (μ₀ : Measure (R.zeroReductive hR).zeroGroup) (p : ℝ≥0∞) :
    HasLpCoefficients (R.zeroReductive hR) (π.restrict R.zeroGroup) μ₀ p ↔
      HasLpCoefficients R π (μ₀.map Subtype.val) p := by
  have hE := R.measurableEmbedding_zeroGroup_val hR
  constructor
  · intro h v hv w hw
    rw [hE.memLp_map_measure_iff]
    exact h v ((R.mem_kFiniteVectors_restrict_iff hR π v).mpr hv)
      w ((R.mem_kFiniteVectors_restrict_iff hR π w).mpr hw)
  · intro h v hv w hw
    have hvw := h v ((R.mem_kFiniteVectors_restrict_iff hR π v).mp hv)
      w ((R.mem_kFiniteVectors_restrict_iff hR π w).mp hw)
    rw [hE.memLp_map_measure_iff] at hvw
    exact hvw

end RealReductiveGroup

/-- **Proof of `CompactCentreTemperedStatement`**: combine
`isUnitaryOnZeroGroup_restrict_iff` with `hasLpCoefficients_restrict_iff`. -/
theorem compactCentreTempered : CompactCentreTemperedStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR π
  refine ⟨(R.isUnitaryOnZeroGroup_restrict_iff hR π).symm, ?_⟩
  intro _ _ _ _ μ μ₀ hμ
  subst hμ
  exact ⟨and_congr (R.isUnitaryOnZeroGroup_restrict_iff hR π).symm
      (forall_congr' fun p => imp_congr_right fun _ =>
        (R.hasLpCoefficients_restrict_iff hR π μ₀ _).symm),
    and_congr (R.isUnitaryOnZeroGroup_restrict_iff hR π).symm
      (R.hasLpCoefficients_restrict_iff hR π μ₀ 2).symm⟩

end Langlands.RealReductive
