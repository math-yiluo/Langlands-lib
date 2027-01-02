import Langlands.Endoscopy.Weighted.OrdinaryAdelicFixed
import Langlands.Endoscopy.Weighted.RestrictedCompactLevels

/-! # Compact labels of the ordinary restricted product -/

noncomputable section
universe u v w a b c r s
open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.Plancherel
open scoped CategoryTheory.MonObj ValuativeRel Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.OrdinaryPlace
open LangSubgroup LangSubgroup.IndexedOrbits CyclicTwists LocalLieFamily
section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : OrdinaryPlace F)

/-- Common kernel of the absolute values of all rational characters. -/
def compact : Subgroup P.rational := rationalCommonNormKernel P.chart.T.toGrp

theorem compact_map (n : ℕ) : P.compact.map (P.diagonalMap n) = P.chart.cycleCompact n := by
  rw [diagonalMap, ← Subgroup.map_map]
  rfl

theorem compact_fixed (n : ℕ) (h : P.compact ≤ P.level) :
    P.chart.cycleCompact n ≤ (P.subgroup.cycle n).fixed.comap (P.orbits.cycle n).orbits.embed := by
  rw [← P.compact_map]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(P.diagonal_level n x).mpr (h hx), ?_⟩
  exact ((P.orbits.cycle n).compat _).trans (congrArg (P.orbits.cycle n).orbits.embed
    ((P.cycle_fixed_iff n _).mpr ⟨x, rfl⟩))

/-- The ordinary compact multiplicity space of a local chamber cell. -/
abbrev labels (hs : P.U.Standard) (z : P.cell) := (P.U.localLabels P.b 1 hs).X z.1 z.2

/-- Volume is independent of the coefficient on the rational class. -/
theorem volume_labels (hs : P.U.Standard) (χ : LeviClasses (P.U.y P.b) → ℂ) (z : P.cell) :
    (P.U.localBlock P.b χ).ν z.1 ((P.U.localCells P.b χ).region z.1 z.2) =
      (Nat.card (P.labels hs z) : ℝ≥0∞) :=
  (P.U.localLabels P.b χ hs).volume z.1 z.2
end

variable {V : Type u} {F : V → Type u} [∀ i, Field (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, IsNonarchimedeanLocalField (F i)]
  (P : ∀ i, OrdinaryPlace.{u,v,w,a,b,c} (F i)) (n : V → ℕ)
local notation "R₀" => IndexedOrbits.family (cyclic P n)

/-- The rational adelic compact subgroup in the chart coordinates. -/
def compactAdeles : Subgroup (adeles P) where
  carrier := {t | ∀ i, t i ∈ (P i).compact}
  one_mem' := fun i => (P i).compact.one_mem
  mul_mem' := fun hx hy i => (P i).compact.mul_mem (hx i) (hy i)
  inv_mem' := fun hx i => (P i).compact.inv_mem (hx i)

abbrev cycleLevel (i : V) := (P i).chart.cycleCompact (n i)

theorem compact_image : (compactAdeles P).map (extension P n) =
    (R₀).productLevel (cycleLevel P n) := by
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    change (P i).diagonalMap (n i) (t i) ∈ (P i).chart.cycleCompact (n i)
    rw [← (P i).compact_map]
    exact ⟨t i, ht i, rfl⟩
  · intro h
    have hr (i : V) : z i ∈ (P i).compact.map ((P i).diagonalMap (n i)) := by
      rw [(P i).compact_map]
      exact h i
    have hf := (mem_fixed_iff P n z).mpr fun i =>
      show z i ∈ ((P i).diagonalMap (n i)).range from
        let ⟨t, _, ht⟩ := hr i; ⟨t, ht⟩
    obtain ⟨t, ht⟩ := show z ∈ (extension P n).range from (extension_range P n).symm ▸ hf
    refine ⟨t, ?_, ht⟩
    intro i
    obtain ⟨a, ha, he⟩ := hr i
    have he' : (P i).diagonalMap (n i) (t i) = z i :=
      congrArg (fun u : (R₀).center => u i) ht
    exact ((P i).diagonal_injective (n i) (he.trans he'.symm)) ▸ ha

variable (hs : ∀ i, (P i).U.Standard)

/-- The local compact label is unchanged by the normalization of orbit
representatives or by the cyclic product. -/
def label (i : V) (z : (P i).cell) : (P i).labels (hs i) z ≃
    cycleLevel P n i ⧸ ((R₀).level i z).subgroupOf (cycleLevel P n i) := by
  rw [family_level]
  exact (P i).chart.indexedCycleLabels (P i).Fr (P i).geometric (n i) (hs i) 1 z

include hs in
theorem level_le (i : V) (z : (P i).cell) : (R₀).level i z ≤ cycleLevel P n i := by
  rw [family_level]
  exact (P i).chart.indexedCycle_level_le (P i).Fr (P i).geometric (n i) (hs i) z

include hs in
theorem index_ne_zero (i : V) (z : (P i).cell) :
    ((R₀).level i z).relIndex (cycleLevel P n i) ≠ 0 := by
  rw [family_level]
  exact (P i).chart.indexedCycle_index_ne_zero (P i).Fr (P i).geometric (n i) (hs i) z

private theorem fixed_at_place {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type r}
    {Y : V → Type s} [∀ i, AddCommGroup (Y i)]
    (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i)) (i : V) :
    ((IndexedOrbits.family O).place i).embed = (O i).orbits.embed := rfl

theorem level_fixed (i : V) (hi : (P i).compact ≤ (P i).level) :
    cycleLevel P n i ≤ ((P i).subgroup.cycle (n i)).fixed.comap ((R₀).place i).embed := by
  rw [fixed_at_place]
  exact (P i).compact_fixed (n i) hi

include hs in
theorem levels (h : ∀ᶠ i in cofinite, (P i).compact ≤ (P i).level)
    (A : FrobeniusCentralizer (R₀).center) (j : (R₀).center) [Finite ((R₀).Index A j)] :
    ∃ Z : Finset V, ∀ Z' : Finset V, Z ⊆ Z' →
      OrbitFamily.DegreeCut.Levels R₀ A j (cycleLevel P n) Z' :=
  (R₀).exists_levels (cycleLevel P n) A j (level_le P n hs) (index_ne_zero P n hs)
    (h.mono (level_fixed P n))

end Langlands.Endoscopy.Weighted.OrdinaryPlace
