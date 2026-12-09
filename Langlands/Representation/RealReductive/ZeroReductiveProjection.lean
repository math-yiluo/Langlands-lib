import Langlands.Representation.RealReductive.ZeroReductive
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The projections `G → ⁰G` and `G → A_G` for groups of inner type

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` of inner type, part (i) of
`SplitComponentProductStatement` (proved as `splitComponentProduct`) gives an isomorphism of
topological groups `⁰G × A_G ≃ₜ* G`, `(m, a) ↦ m a`, with `A_G = R.splitComponent` central.
This module fixes such an isomorphism (`zeroSplitEquiv`) and defines from it the two
projections, continuous group homomorphisms `zeroProjection : G →* ⁰G` and
`splitProjection : G →* A_G` with `g = zeroProjection g * splitProjection g`.

It proves that the real reductive group `R.zeroReductive hR` on `⁰G` satisfies
`⁰(⁰G) = ⁰G` (`zeroGroup_zeroReductive`): a continuous character of `⁰G` extends to the
continuous character `χ ∘ zeroProjection` of `G`. Consequently the inclusion
`(R.zeroReductive hR).zeroGroup → R.zeroGroup` is a homeomorphism (`zeroGroupHomeomorph`) and,
for Borel structures, a measurable equivalence (`zeroGroupMeasurableEquiv`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)

include hR in
/-- Under inner type, the split component `A_G` is central (part (i) of
`SplitComponentProductStatement`). -/
theorem splitComponent_le_center : R.splitComponent ≤ Subgroup.center G :=
  ((splitComponentProduct 𝔸 G R).2.2 hR).1.1

include hR in
/-- Under inner type, every element of `A_G` commutes with every element of `G`. -/
theorem splitComponent_commute (a : R.splitComponent) (g : G) : (a : G) * g = g * a :=
  (Subgroup.mem_center_iff.mp (R.splitComponent_le_center hR a.property) g).symm

/-- **The product decomposition** `⁰G × A_G ≃ₜ* G`, `(m, a) ↦ m a`, of a group of inner type: a
choice of the isomorphism of part (i) of `SplitComponentProductStatement`. -/
def zeroSplitEquiv : (R.zeroGroup × R.splitComponent) ≃ₜ* G :=
  ((splitComponentProduct 𝔸 G R).2.2 hR).1.2.choose

@[simp] theorem zeroSplitEquiv_apply (x : R.zeroGroup × R.splitComponent) :
    R.zeroSplitEquiv hR x = (x.1 : G) * (x.2 : G) :=
  ((splitComponentProduct 𝔸 G R).2.2 hR).1.2.choose_spec x

/-- **The projection `G → ⁰G`** along `A_G`, a continuous group homomorphism. -/
def zeroProjection : G →* R.zeroGroup :=
  (MonoidHom.fst R.zeroGroup R.splitComponent).comp (R.zeroSplitEquiv hR).symm.toMonoidHom

/-- **The projection `G → A_G`** along `⁰G`, a continuous group homomorphism. -/
def splitProjection : G →* R.splitComponent :=
  (MonoidHom.snd R.zeroGroup R.splitComponent).comp (R.zeroSplitEquiv hR).symm.toMonoidHom

theorem continuous_zeroProjection : Continuous (R.zeroProjection hR) :=
  continuous_fst.comp (R.zeroSplitEquiv hR).symm.continuous

theorem continuous_splitProjection : Continuous (R.splitProjection hR) :=
  continuous_snd.comp (R.zeroSplitEquiv hR).symm.continuous

/-- `g = zeroProjection g * splitProjection g`. -/
theorem zeroProjection_mul_splitProjection (g : G) :
    (R.zeroProjection hR g : G) * (R.splitProjection hR g : G) = g := by
  have h := (R.zeroSplitEquiv hR).apply_symm_apply g
  rw [zeroSplitEquiv_apply] at h
  exact h

/-- `g = splitProjection g * zeroProjection g`. -/
theorem splitProjection_mul_zeroProjection (g : G) :
    (R.splitProjection hR g : G) * (R.zeroProjection hR g : G) = g := by
  rw [R.splitComponent_commute hR (R.splitProjection hR g), R.zeroProjection_mul_splitProjection]

/-- The projections of a product `m a`, `m ∈ ⁰G`, `a ∈ A_G`. -/
theorem symm_zeroSplitEquiv_mul (m : R.zeroGroup) (a : R.splitComponent) :
    (R.zeroSplitEquiv hR).symm ((m : G) * (a : G)) = (m, a) := by
  rw [(R.zeroSplitEquiv hR).symm_apply_eq, zeroSplitEquiv_apply]

theorem zeroProjection_mul (m : R.zeroGroup) (a : R.splitComponent) :
    R.zeroProjection hR ((m : G) * (a : G)) = m := by
  change ((R.zeroSplitEquiv hR).symm ((m : G) * (a : G))).1 = m
  rw [symm_zeroSplitEquiv_mul]

theorem splitProjection_mul (m : R.zeroGroup) (a : R.splitComponent) :
    R.splitProjection hR ((m : G) * (a : G)) = a := by
  change ((R.zeroSplitEquiv hR).symm ((m : G) * (a : G))).2 = a
  rw [symm_zeroSplitEquiv_mul]

@[simp] theorem zeroProjection_zeroGroup (m : R.zeroGroup) : R.zeroProjection hR (m : G) = m := by
  simpa using R.zeroProjection_mul hR m 1

@[simp] theorem splitProjection_zeroGroup (m : R.zeroGroup) :
    R.splitProjection hR (m : G) = 1 := by
  simpa using R.splitProjection_mul hR m 1

@[simp] theorem zeroProjection_splitComponent (a : R.splitComponent) :
    R.zeroProjection hR (a : G) = 1 := by
  simpa using R.zeroProjection_mul hR 1 a

@[simp] theorem splitProjection_splitComponent (a : R.splitComponent) :
    R.splitProjection hR (a : G) = a := by
  simpa using R.splitProjection_mul hR 1 a

include hR in
/-- `⁰G ∩ A_G = 1`. -/
theorem eq_one_of_mem_zeroGroup_of_mem_splitComponent {g : G} (h₀ : g ∈ R.zeroGroup)
    (hA : g ∈ R.splitComponent) : g = 1 := by
  have h := R.splitProjection_zeroGroup hR ⟨g, h₀⟩
  rw [show ((⟨g, h₀⟩ : R.zeroGroup) : G) = ((⟨g, hA⟩ : R.splitComponent) : G) from rfl,
    splitProjection_splitComponent] at h
  exact congrArg Subtype.val h

/-- **`⁰(⁰G) = ⁰G`** for a group of inner type: every continuous homomorphism
`χ : ⁰G → ℝˣ` is the restriction of the continuous homomorphism `χ ∘ zeroProjection` of `G`,
whose square is trivial on `⁰G`. -/
theorem zeroGroup_zeroReductive : (R.zeroReductive hR).zeroGroup = ⊤ := by
  refine eq_top_iff.mpr fun m _ => ?_
  rw [mem_zeroGroup]
  intro χ hχ
  have h := m.property (χ.comp (R.zeroProjection hR)) (hχ.comp (R.continuous_zeroProjection hR))
  rwa [MonoidHom.comp_apply, zeroProjection_zeroGroup] at h

theorem mem_zeroGroup_zeroReductive (m : R.zeroGroup) : m ∈ (R.zeroReductive hR).zeroGroup := by
  rw [R.zeroGroup_zeroReductive hR]
  exact Subgroup.mem_top m

/-- **The inclusion `⁰(⁰G) → ⁰G` is a homeomorphism**, by `zeroGroup_zeroReductive`. -/
def zeroGroupHomeomorph : (R.zeroReductive hR).zeroGroup ≃ₜ R.zeroGroup where
  toFun := Subtype.val
  invFun m := ⟨m, R.mem_zeroGroup_zeroReductive hR m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

@[simp] theorem coe_zeroGroupHomeomorph :
    ⇑(R.zeroGroupHomeomorph hR) = Subtype.val :=
  rfl

@[simp] theorem zeroGroupHomeomorph_symm_apply (m : R.zeroGroup) :
    ((R.zeroGroupHomeomorph hR).symm m : R.zeroGroup) = m :=
  rfl

/-- **The inclusion `⁰(⁰G) → ⁰G` is a measurable equivalence** for Borel structures on both
groups. -/
def zeroGroupMeasurableEquiv [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace (R.zeroReductive hR).zeroGroup]
    [BorelSpace (R.zeroReductive hR).zeroGroup] :
    (R.zeroReductive hR).zeroGroup ≃ᵐ R.zeroGroup :=
  (R.zeroGroupHomeomorph hR).toMeasurableEquiv

@[simp] theorem coe_zeroGroupMeasurableEquiv [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] [MeasurableSpace (R.zeroReductive hR).zeroGroup]
    [BorelSpace (R.zeroReductive hR).zeroGroup] :
    ⇑(R.zeroGroupMeasurableEquiv hR) = Subtype.val :=
  rfl

/-- The inclusion `⁰(⁰G) → ⁰G` is a measurable embedding for Borel structures. -/
theorem measurableEmbedding_zeroGroup_val [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] [MeasurableSpace (R.zeroReductive hR).zeroGroup]
    [BorelSpace (R.zeroReductive hR).zeroGroup] :
    MeasurableEmbedding
      (Subtype.val : (R.zeroReductive hR).zeroGroup → R.zeroGroup) :=
  (R.zeroGroupMeasurableEquiv hR).measurableEmbedding

end Langlands.RealReductive.RealReductiveGroup
