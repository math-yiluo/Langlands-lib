import Langlands.Representation.RealReductive.CartanFullLevi
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.RefinedStandardInductionStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroGroupRestriction

/-! # Restriction of discrete series from the full Levi to its zero Levi -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (π : HilbertRepresentation.{v, w} P.leviSubgroup)

local notation "L" => P.leviGroup
local notation "M" => P.zeroLevi
local notation "δ" => π.restrictToZeroLevi P

/-- The restricted action is unitary when the full Levi action is unitary on its zero group. -/
theorem isUnitary_restrictToZeroLevi_of_isUnitaryOnZeroGroup
    (hπ : IsUnitaryOnZeroGroup L π) : (δ).IsUnitary := by
  intro m x y
  exact hπ (P.leviZeroGroupEquiv.symm m) x y

/-- The maximal compact subgroups of the two Levis have the same orbits in the restricted
representation, so the two notions of a finite vector agree. -/
theorem mem_kFiniteVectors_restrictToZeroLevi_iff (x : π.Space) :
    x ∈ Archimedean.kFiniteVectors
        (Archimedean.linearRepresentation (δ).action) (M).maximalCompact ↔
      x ∈ Archimedean.kFiniteVectors
        (Archimedean.linearRepresentation π.action) (L).maximalCompact := by
  have hrange :
      (Set.range fun k : (M).maximalCompact => (δ).action (k : P.zeroLeviSubgroup) x) =
        Set.range fun k : (L).maximalCompact => π.action (k : P.leviSubgroup) x := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      let a : P.leviSubgroup := ⟨k.val.val, k.val.property.1⟩
      have ha : a ∈ (L).maximalCompact := by
        rw [P.leviGroup_maximalCompact]
        change k.val.val ∈ R.maximalCompact
        exact (congrArg (fun K : Subgroup P.zeroLeviSubgroup => k.val ∈ K)
          P.zeroLevi_maximalCompact).mp k.property
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      let a : P.zeroLeviSubgroup :=
        P.leviZeroGroupEquiv ⟨k, (L).maximalCompact_le_zeroGroup k.property⟩
      have ha : a ∈ (M).maximalCompact := by
        rw [P.zeroLevi_maximalCompact]
        change k.val.val ∈ R.maximalCompact
        exact (congrArg (fun K : Subgroup P.leviSubgroup => k.val ∈ K)
          P.leviGroup_maximalCompact).mp k.property
      exact ⟨⟨a, ha⟩, rfl⟩
  change FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : (M).maximalCompact => (δ).action (k : P.zeroLeviSubgroup) x)) ↔
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : (L).maximalCompact => π.action (k : P.leviSubgroup) x))
  rw [hrange]
  rfl

/-- Square-integrability on the zero slice passes to `M`, with the transported measure. -/
theorem isDiscreteSeries_restrictToZeroLevi {μ : Measure (L).zeroGroup}
    (hπ : IsDiscreteSeries L π μ) :
    IsDiscreteSeries M δ (μ.map P.leviZeroSliceEquiv) := by
  refine ⟨fun g => P.isUnitary_restrictToZeroLevi_of_isUnitaryOnZeroGroup π hπ.1 g.val, ?_⟩
  intro x hx y hy
  let e := P.leviZeroSliceEquiv.toHomeomorph.toMeasurableEquiv
  apply (e.memLp_map_measure_iff).mpr
  exact hπ.2 x ((P.mem_kFiniteVectors_restrictToZeroLevi_iff π x).mp hx)
    y ((P.mem_kFiniteVectors_restrictToZeroLevi_iff π y).mp hy)

/-- A discrete series of the full Levi modulo its split component restricts to an irreducible
discrete series of `M`. The split action by scalars preserves every invariant subspace of
the restricted action. -/
theorem isIrreducibleDiscreteSeries_restrictToZeroLevi
    (hL : (L).IsInnerType) {μ : Measure (L).zeroGroup} (hμ : μ.IsHaarMeasure)
    {χ : (L).splitComponent →* ℂˣ} (hπ : (L).IsDiscreteSeriesModuloSplit μ χ π) :
    (M).IsIrreducibleDiscreteSeries δ := by
  have hirr₀ : (π.restrict (L).zeroGroup).IsIrreducible :=
    ((L).isIrreducible_iff_restrict hL χ π
      (by simpa only [Units.val_inv_eq_inv_val] using hπ.2.2.2)).mp hπ.1
  have hirr : (δ).IsIrreducible := by
    refine ⟨hirr₀.1, fun W hclosed hstable => hirr₀.2 W hclosed ?_⟩
    exact fun g x hx => hstable (P.leviZeroGroupEquiv g) x hx
  have hunit := P.isUnitary_restrictToZeroLevi_of_isUnitaryOnZeroGroup π hπ.2.1.1
  have : μ.IsHaarMeasure := hμ
  exact ⟨hirr, (M).isAdmissible_of_isIrreducible_isUnitary δ hirr hunit,
    inferInstanceAs (MeasurableSpace P.zeroLevi.zeroGroup),
    inferInstanceAs (BorelSpace P.zeroLevi.zeroGroup),
    μ.map P.leviZeroSliceEquiv, P.leviZeroSliceEquiv.isHaarMeasure_map μ,
    P.isDiscreteSeries_restrictToZeroLevi π hπ.2.1⟩

end Langlands.RealReductive.ParabolicPair
