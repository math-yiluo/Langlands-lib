import Langlands.Representation.RealReductive.SplitComponentProductProof

/-!
# The linear real reductive structure on `⁰G`

For `R : RealReductiveGroup 𝔸 G` of inner type, `R.zeroReductive` equips `R.zeroGroup`
with the restricted realization in `𝔸ˣ` and the involution of `R`. Its hull and equations
are the character-square hull and equations for a chosen integral weight basis of
`R.lieSplitComponent`. The construction uses parts (o) and (ii) of
`SplitComponentProductStatement`.

See Wallach, *Real Reductive Groups I* (1988), §§2.2.2–2.2.4, printed pp. 48–49, and
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, 2nd ed. (2000), §§0.3.1–0.3.2, printed p. 5.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- A choice of integral weight basis of the standard split Lie algebra, using part (o) of
`SplitComponentProductStatement`. -/
def integralWeightBasis :
    Σ d : ℕ, {b : Module.Basis (Fin d) ℝ R.lieSplitComponent // R.IsIntegralWeightBasis b} :=
  let hex := (splitComponentProduct 𝔸 G R).2.1.1
  ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec⟩

/-- The linear real reductive structure on `⁰G` for an inner-type group. Its hull is the
character-square hull associated to `R.integralWeightBasis`. -/
def zeroReductive (hR : R.IsInnerType) : RealReductiveGroup 𝔸 R.zeroGroup := by
  let basis := R.integralWeightBasis
  let b := basis.2.1
  have h := splitComponentProduct 𝔸 G R
  have hHull := h.2.1.2 basis.1 b basis.2.2
  have hImage := (h.2.2 hR).2 basis.1 b basis.2.2
  let hull : Subgroup 𝔸ˣ :=
    { carrier := R.zeroHull b
      one_mem' := hHull.2.2.1
      mul_mem' := fun hu hv => hHull.2.2.2.1 _ hu _ hv
      inv_mem' := fun hu => hHull.2.2.2.2.1 _ hu }
  exact
    { dagger := R.dagger
      dagger_isPositive := R.dagger_isPositive
      toUnits := R.toUnits.comp R.zeroGroup.subtype
      isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      equations := R.zeroHullEquations b
      equations_le := hHull.1
      hull := hull
      mem_hull := hHull.2.1
      dagger_mem_hull := hHull.2.2.2.2.2.1
      range_le := by
        rintro _ ⟨g, rfl⟩
        exact (hImage.1 (g : G)).mp g.property
      isOpen_range := by
        rw [Subgroup.coe_subgroupOf, MonoidHom.range_comp, Subgroup.range_subtype,
          Subgroup.coe_map]
        exact hImage.2.1
      dagger_mem_range := fun g => by
        obtain ⟨g', hg', hdagger⟩ := hImage.2.2 (g : G) g.property
        exact ⟨⟨g', hg'⟩, hdagger⟩ }

@[simp] theorem zeroReductive_toUnits_apply (hR : R.IsInnerType) (g : R.zeroGroup) :
    (R.zeroReductive hR).toUnits g = R.toUnits (g : G) :=
  rfl

@[simp] theorem zeroReductive_dagger (hR : R.IsInnerType) :
    (R.zeroReductive hR).dagger = R.dagger :=
  rfl

@[simp] theorem zeroReductive_hull (hR : R.IsInnerType) :
    ((R.zeroReductive hR).hull : Set 𝔸ˣ) = R.zeroHull R.integralWeightBasis.2.1 :=
  rfl

/-- The Cartan-fixed subgroup on `⁰G` is the restriction of the Cartan-fixed subgroup of `G`. -/
theorem zeroReductive_maximalCompact (hR : R.IsInnerType) :
    (R.zeroReductive hR).maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup := by
  ext g
  change g ∈ (R.zeroReductive hR).maximalCompact ↔ (g : G) ∈ R.maximalCompact
  rw [mem_maximalCompact_iff_dagger_mul_self, mem_maximalCompact_iff_dagger_mul_self,
    zeroReductive_dagger, zeroReductive_toUnits_apply]

end Langlands.RealReductive.RealReductiveGroup
