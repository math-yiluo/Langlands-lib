import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroGroupRestriction
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-! # Restriction of the ambient representation and character to the full zero Levi -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Langlands.RealReductive

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (π : HilbertRepresentation.{v, w} G)

local notation "M" => P.zeroLevi
local notation "δ" => π.restrict P.zeroLeviSubgroup

/-- The restriction preserves unitarity on the ambient zero group in the same Hilbert space. -/
theorem isUnitary_restrict_zeroLevi_of_isUnitaryOnZeroGroup (hπ : IsUnitaryOnZeroGroup R π) :
    (δ).IsUnitary :=
  fun m x y => hπ ⟨m, P.zeroLeviSubgroup_le_zeroGroup m.property⟩ x y

variable (hP : P.leviSubgroup = ⊤)

include hP in
private theorem mem_kFiniteVectors_restrict_fullZeroLevi_iff (x : π.Space) :
    x ∈ Archimedean.kFiniteVectors
        (Archimedean.linearRepresentation (δ).action) (M).maximalCompact ↔
      x ∈ Archimedean.kFiniteVectors
        (Archimedean.linearRepresentation π.action) R.maximalCompact := by
  have hrange :
      (Set.range fun k : (M).maximalCompact => (δ).action (k : P.zeroLeviSubgroup) x) =
        (Set.range fun k : R.maximalCompact => π.action (k : G) x) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      have hk : (k : G) ∈ R.maximalCompact :=
        (congrArg (fun K : Subgroup P.zeroLeviSubgroup => k.val ∈ K)
          P.zeroLevi_maximalCompact).mp k.property
      exact ⟨⟨k.val.val, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      let a := P.fullLeviZeroGroupEquiv hP ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
      have ha : a ∈ (M).maximalCompact := by
        rw [P.zeroLevi_maximalCompact]
        exact k.property
      exact ⟨⟨a, ha⟩, rfl⟩
  change FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : (M).maximalCompact => (δ).action (k : P.zeroLeviSubgroup) x)) ↔
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) x))
  rw [hrange]
  rfl

local notation "e" => P.fullLeviSliceEquiv hP

include hP in
/-- A discrete series modulo the ambient split component restricts to an irreducible discrete
series of the full zero Levi. Haar measure is transported by the slice equivalence. -/
theorem isIrreducibleDiscreteSeries_restrict_fullZeroLevi (hI : R.IsInnerType)
    {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure) {χ : R.splitComponent →* ℂˣ}
    (hπ : R.IsDiscreteSeriesModuloSplit μ χ π) : (M).IsIrreducibleDiscreteSeries δ := by
  have hirr₀ : (π.restrict R.zeroGroup).IsIrreducible :=
    (R.isIrreducible_iff_restrict hI χ π
      (by simpa only [Units.val_inv_eq_inv_val] using hπ.2.2.2)).mp hπ.1
  have hirr : (δ).IsIrreducible := by
    refine ⟨hirr₀.1, fun W hclosed hstable => hirr₀.2 W hclosed ?_⟩
    exact fun g x hx => hstable (P.fullLeviZeroGroupEquiv hP g) x hx
  have hunit := P.isUnitary_restrict_zeroLevi_of_isUnitaryOnZeroGroup π hπ.2.1.1
  let : μ.IsHaarMeasure := hμ
  refine ⟨hirr, (M).isAdmissible_of_isIrreducible_isUnitary δ hirr hunit,
    inferInstanceAs (MeasurableSpace (M).zeroGroup), inferInstanceAs (BorelSpace (M).zeroGroup),
    μ.map e, (e).isHaarMeasure_map μ, fun g => hunit g.val, ?_⟩
  intro x hx y hy
  let em := (e).toHomeomorph.toMeasurableEquiv
  apply (em.memLp_map_measure_iff).mpr
  exact hπ.2.1.2 x ((P.mem_kFiniteVectors_restrict_fullZeroLevi_iff π hP x).mp hx)
    y ((P.mem_kFiniteVectors_restrict_fullZeroLevi_iff π hP y).mp hy)

private theorem mem_testFunction_comp_fullLeviZeroGroupEquiv (hI : R.IsInnerType)
    {f : P.zeroLeviSubgroup → ℂ} (hf : f ∈ TestFunction M 1) :
    f ∘ P.fullLeviZeroGroupEquiv hP ∈ TestFunction (R.zeroReductive hI) 1 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := (R.zeroReductive hI).expChartedSpace
  let := (M).expChartedSpace
  have h := ((M).mem_testFunction_of_fullSlice P.zeroLevi_zeroGroup_eq_top
    (P.fullLevi_zeroLevi_lieSplitComponent hP hI)).mp hf
  have hs := (R.zeroReductive hI).contMDiff_toUnitsEquiv M (P.fullLeviZeroGroupEquiv hP) (fun _ => rfl)
  exact ((R.zeroReductive hI).mem_testFunction_of_fullSlice (R.zeroGroup_zeroReductive hI)
    (R.zeroReductive_lieSplitComponent hI)).mpr
      ⟨h.1.comp hs, h.2.comp_homeomorph (P.fullLeviZeroGroupEquiv hP).toHomeomorph⟩

/-- The ambient regular character represents the restricted trace on the full zero Levi under
transport of Haar measure along the slice equivalence. -/
theorem isRegularCharacterFunction_restrict_fullZeroLevi (hI : R.IsInnerType)
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ) {μ : Measure R.zeroGroup} {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsRegularCharacterFunction δ 1 (μ.map e) (Θ ∘ (e).symm) := by
  let em := (e).toHomeomorph.toMeasurableEquiv
  have hreg : ContinuousOn (Θ ∘ (e).symm) {m : (M).zeroGroup | (M).IsRegular m} :=
    hΘ.1.comp (e).symm.continuous.continuousOn (fun m hm => by
      change R.weylDiscriminant ((e).symm m : G) ≠ 0
      rw [← P.fullLevi_zeroLevi_weylDiscriminant hP hI]
      have he : P.fullLeviZeroGroupEquiv hP ((e).symm m) = m.val :=
        congrArg Subtype.val ((e).apply_symm_apply m)
      rwa [he])
  have htest (f : P.zeroLeviSubgroup → ℂ) (hf : f ∈ TestFunction M 1) :
      Integrable (fun m : (M).zeroGroup => f m * Θ ((e).symm m)) (μ.map e) ∧
      HasTraceOn (δ).action (M).zeroGroup (μ.map e) f
        (∫ m : (M).zeroGroup, f m * Θ ((e).symm m) ∂(μ.map e)) := by
    let F := R.extendTestFunction hI χ (f ∘ P.fullLeviZeroGroupEquiv hP)
    have hF := R.extendTestFunction_mem_testFunction hI χ (Units.continuous_val.comp hχ)
      (P.mem_testFunction_comp_fullLeviZeroGroupEquiv hP hI hf)
    have heF (z : R.zeroGroup) : F z = f (e z).val :=
      congrFun (R.extendTestFunction_restrict hI χ (f ∘ P.fullLeviZeroGroupEquiv hP)) z
    let s : (M).zeroGroup → ℂ := fun m => f m * Θ ((e).symm m)
    have hs : s ∘ em = fun z : R.zeroGroup => F z * Θ z := by
      funext z
      change f (e z).val * Θ ((e).symm (e z)) = F z * Θ z
      rw [ContinuousMulEquiv.symm_apply_apply, heF]
    refine ⟨(integrable_map_equiv em s).mpr (hs.symm ▸ hΘ.2.1 F hF), ?_⟩
    obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 F hF
    refine ⟨T, hT, ht.trans ?_, fun x => ?_⟩
    · exact ((integral_map_equiv em s).trans (congrArg (fun q => ∫ z, q z ∂μ) hs)).symm
    · let q : (M).zeroGroup → π.Space := fun m => f m • (δ).action m x
      have hq : q ∘ em = fun z : R.zeroGroup => F z • π.action z.val x := by
        funext z
        change f (e z).val • π.action z.val x = F z • π.action z.val x
        rw [heF]
      refine ⟨(integrable_map_equiv em q).mpr (hq.symm ▸ (hI x).1), (hI x).2.trans ?_⟩
      exact ((integral_map_equiv em q).trans (congrArg (fun p => ∫ z, p z ∂μ) hq)).symm
  exact ⟨hreg, fun f hf => (htest f hf).1, fun f hf => (htest f hf).2⟩

end Langlands.RealReductive.ParabolicPair
