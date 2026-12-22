import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentRealization
import Langlands.Representation.Archimedean.UnitaryIndexTwoSplitting
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum

/-! Restricting unitary coefficients and irreducible Hilbert summands. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis MeasureTheory
open scoped _root_.InnerProductSpace

universe u v w d
variable {H : Type v} [Group H] [TopologicalSpace H]
  {G : Type w} [Group G] [TopologicalSpace G] (c : Component H G)
  (π : HilbertRepresentation.{w,d} G)

/-- Restriction to the subgroup in its own realization. -/
abbrev onSubgroup : HilbertRepresentation.{v,d} H := π.comap c.inc c.embedding.continuous

theorem outside_range : c.ε ∉ c.inc.range := by
  rintro ⟨x,hx⟩
  exact c.outside x hx.symm

theorem range_index : c.inc.range.index = 2 := by
  refine Subgroup.index_eq_two_iff_exists_notMem_and'.mpr ⟨c.ε, c.outside_range, ?_⟩
  intro g
  rcases c.cover g with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact Or.inr ⟨x,rfl⟩
  · exact Or.inl ⟨x, by rw [← mul_assoc, c.square, one_mul]⟩

/-- Closed irreducible subspaces for the restriction, expressed in the original space. -/
abbrev Constituent (V : Submodule ℂ π.Space) :=
  IsIrreducibleSubrepresentation (linearRepresentation (π.action.comp c.inc.range.subtype)) V

/-- Hilbert realization of a constituent on the subgroup. -/
def part {V : Submodule ℂ π.Space} (hV : c.Constituent π V) : HilbertRepresentation.{v,d} H where
  Space := V
  completeSpace := hV.1.completeSpace_coe
  action := invariantSubmoduleRepresentation (c.onSubgroup π).action V
    (fun x v => hV.2.2.1 ⟨c.inc x, x, rfl⟩ v v.property)
  continuous_action := isContinuousRepresentation_invariantSubmodule _ _ _
    (c.onSubgroup π).continuous_action

theorem part_irreducible {V : Submodule ℂ π.Space} (hV : c.Constituent π V) :
    (c.part π hV).IsIrreducible := by
  have h := isTopologicallyIrreducible_invariantSubmodule π.action c.inc.range V hV
  refine ⟨h.1, fun W hc hi => h.2 W hc ?_⟩
  rintro ⟨g,x,rfl⟩ v hv
  exact hi x v hv

theorem part_unitary (hu : π.IsUnitary) {V : Submodule ℂ π.Space} (hV : c.Constituent π V) :
    (c.part π hV).IsUnitary := fun g x y => hu (c.inc g) (V.subtype x) (V.subtype y)

/-- In the reducible case the actual reflection sends each summand onto the other. -/
theorem restriction_cases (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    (c.onSubgroup π).IsIrreducible ∨
      ∃ V : Submodule ℂ π.Space, c.Constituent π V ∧ c.Constituent π Vᗮ ∧
        V.map (π.action c.ε).toLinearMap = Vᗮ ∧ Vᗮ.map (π.action c.ε).toLinearMap = V := by
  rcases irreducible_or_unitaryIndexTwoSplitting π.action c.inc.range c.range_index hu hi with
    h | h
  · refine Or.inl ⟨h.1, fun W hc hW => h.2 W hc ?_⟩
    rintro ⟨g,x,rfl⟩ v hv
    exact hW x v hv
  · obtain ⟨s⟩ := h
    have he := s.map_eq_orthogonal c.ε c.outside_range
    refine Or.inr ⟨s.summand,s.irreducible_summand,s.irreducible_orthogonal,he,?_⟩
    rw [← he, ← Submodule.map_comp]
    have eq : (π.action c.ε).toLinearMap.comp (π.action c.ε).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      change (π.action c.ε * π.action c.ε) v = v
      rw [← map_mul, c.square, map_one]
      rfl
    rw [eq, Submodule.map_id]

variable {K : Subgroup G} {L : Subgroup H}

theorem finite_iff (hk : c.ε ∈ K) (hl : ∀ x, c.inc x ∈ K ↔ x ∈ L) (x : π.Space) :
    x ∈ kFiniteVectors (linearRepresentation π.action) K ↔
      x ∈ kFiniteVectors (linearRepresentation (c.onSubgroup π).action) L := by
  rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
  let V := Submodule.span ℂ (Set.range fun k : L => π.action (c.inc k) x)
  constructor
  · intro hf
    let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => π.action k x)) := hf
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (Set.range fun k : K => π.action k x))
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨c.inc k,(hl _).mpr k.property⟩,rfl⟩
  · intro hf
    let : FiniteDimensional ℂ V := hf
    apply Submodule.finiteDimensional_of_le (S₂ := V ⊔ V.map (π.action c.ε).toLinearMap)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,hg⟩,rfl⟩
    change π.action g x ∈ _
    rcases c.cover g with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨y,(hl y).mp hg⟩, rfl⟩)
    · have hy := (hl y).mp ((K.mul_mem_cancel_left hk).mp hg)
      rw [map_mul]
      exact Submodule.mem_sup_right ⟨π.action (c.inc y) x, Submodule.subset_span ⟨⟨y,hy⟩, rfl⟩, rfl⟩

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] [IsTopologicalGroup H] (R : RealReductiveGroup A H)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure R.zeroGroup)

/-- Integrate in both components after removing the split centre of the subgroup. -/
def coefficientMeasure : Measure G :=
  μ.map (fun g : R.zeroGroup => c.inc g) + μ.map (fun g : R.zeroGroup => c.ε * c.inc g)

/-- Unitary tempered coefficient criterion modulo the subgroup split centre. -/
def Tempered (K : Subgroup G) : Prop :=
  π.IsUnitary ∧ ∀ p : ℝ, 2 < p → ∀ x ∈ kFiniteVectors (linearRepresentation π.action) K,
    ∀ y ∈ kFiniteVectors (linearRepresentation π.action) K,
      MemLp (fun g => ⟪x, π.action g y⟫_ℂ) (ENNReal.ofReal p) (c.coefficientMeasure R μ)

variable {c π R μ}

theorem Tempered.restrict (h : c.Tempered π R μ K) (hk : c.ε ∈ K)
    (hl : ∀ x, c.inc x ∈ K ↔ x ∈ R.maximalCompact) : IsTempered R (c.onSubgroup π) μ := by
  refine ⟨fun g => h.1 (c.inc g), ?_⟩
  intro p hp x hx y hy
  have hm := h.2 p hp x ((c.finite_iff π hk hl x).mpr hx) y ((c.finite_iff π hk hl y).mpr hy)
  have hle : μ.map (fun g : R.zeroGroup => c.inc g) ≤ c.coefficientMeasure R μ :=
    Measure.le_add_right le_rfl
  exact (hm.mono_measure hle).comp_of_map
    (c.embedding.continuous.comp continuous_subtype_val).measurable.aemeasurable

omit [MeasurableSpace G] [BorelSpace G] in
theorem tempered_part (h : IsTempered R (c.onSubgroup π) μ) {V : Submodule ℂ π.Space}
    (hV : c.Constituent π V) : IsTempered R (c.part π hV) μ := by
  have inc {x : (c.part π hV).Space}
      (hx : x ∈ kFiniteVectors (linearRepresentation (c.part π hV).action) R.maximalCompact) :
      V.subtype x ∈ kFiniteVectors (linearRepresentation (c.onSubgroup π).action) R.maximalCompact :=
    map_mem_kFiniteVectors_of_intertwines_subgroup V.subtype _ (fun _ _ => rfl) hx
  exact ⟨fun g x y => h.1 g (V.subtype x) (V.subtype y),
    fun p hp x hx y hy => h.2 p hp _ (inc hx) _ (inc hy)⟩

/-- Under unitarity the subgroup bounds also control both full components. -/
theorem tempered_of_restrict [IsTopologicalGroup G] (hu : π.IsUnitary)
    (h : IsTempered R (c.onSubgroup π) μ) (hk : c.ε ∈ K)
    (hl : ∀ x, c.inc x ∈ K ↔ x ∈ R.maximalCompact) : c.Tempered π R μ K := by
  refine ⟨hu, ?_⟩
  intro p hp x hx y hy
  have hv : π.action c.ε x ∈ kFiniteVectors (linearRepresentation π.action) K := by
    rw [mem_kFiniteVectors_iff] at hx ⊢
    let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => π.action k x)) := hx
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (Set.range fun k : K => π.action k x))
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    refine ⟨⟨k * c.ε, K.mul_mem k.property hk⟩, ?_⟩
    change π.action ((k : G) * c.ε) x = _
    rw [map_mul]
    rfl
  have hc : Continuous (fun g => ⟪x, π.action g y⟫_ℂ) :=
    continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))
  have hm : Continuous (fun g : R.zeroGroup => c.inc g) :=
    c.embedding.continuous.comp continuous_subtype_val
  have hy' := (c.finite_iff π hk hl y).mp hy
  apply MemLp.add_measure
  · apply (memLp_map_measure_iff hc.aestronglyMeasurable hm.measurable.aemeasurable).mpr
    exact h.2 p hp x ((c.finite_iff π hk hl x).mp hx) y hy'
  · apply (memLp_map_measure_iff hc.aestronglyMeasurable
      (continuous_const.mul hm).measurable.aemeasurable).mpr
    have he : ∀ z, ⟪π.action c.ε x, z⟫_ℂ = ⟪x, π.action c.ε z⟫_ℂ := by
      intro z
      have ht : π.action c.ε (π.action c.ε x) = x := by
        change (π.action c.ε * π.action c.ε) x = _
        rw [← map_mul, c.square, map_one]
        rfl
      exact (hu c.ε (π.action c.ε x) z).symm.trans (by rw [ht])
    apply (h.2 p hp _ ((c.finite_iff π hk hl _).mp hv) y hy').ae_eq
    filter_upwards with g
    change ⟪π.action c.ε x, π.action (c.inc g) y⟫_ℂ = ⟪x, π.action (c.ε * c.inc g) y⟫_ℂ
    rw [he, map_mul]
    rfl

/-- Each irreducible summand has the same coefficient exponent bounds. -/
theorem Tempered.cases (h : c.Tempered π R μ K) (hi : π.IsIrreducible) (hk : c.ε ∈ K)
    (hl : ∀ x, c.inc x ∈ K ↔ x ∈ R.maximalCompact) :
    ((c.onSubgroup π).IsIrreducible ∧ IsTempered R (c.onSubgroup π) μ) ∨
      ∃ (V : Submodule ℂ π.Space) (hV : c.Constituent π V) (hW : c.Constituent π Vᗮ),
        V.map (π.action c.ε).toLinearMap = Vᗮ ∧ Vᗮ.map (π.action c.ε).toLinearMap = V ∧
        (c.part π hV).IsIrreducible ∧ IsTempered R (c.part π hV) μ ∧
        (c.part π hW).IsIrreducible ∧ IsTempered R (c.part π hW) μ := by
  have ht := h.restrict hk hl
  rcases c.restriction_cases π h.1 hi with hirr | ⟨V,hV,hW,h₁,h₂⟩
  · exact Or.inl ⟨hirr, ht⟩
  · exact Or.inr ⟨V,hV,hW,h₁,h₂,c.part_irreducible π hV,tempered_part ht hV,
      c.part_irreducible π hW,tempered_part ht hW⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
