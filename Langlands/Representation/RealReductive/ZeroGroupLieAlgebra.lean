import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-!
# The Lie algebra of `⁰G` and the decomposition `𝔤 = 𝔞_G + ⁰𝔤`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, `R.lieZeroGroup` (module
`Langlands.Representation.RealReductive.CartanSubgroupPolar`) is the subspace of `X ∈ 𝔤` with
`exp (t X) ∈ ⁰G` for all real `t`. This module proves:

* `isCompl_lieSplitComponent_orthogonal`, `lieSplitProjection`,
  `sub_lieSplitProjection_mem_lieZeroGroup`: the split component `𝔞_G = R.lieSplitComponent`
  has a complement for the positive trace form `B(x, y) = Tr(L_{x† y}) + Tr(L_{y† x})`, and
  this complement lies in `R.lieZeroGroup`, since the logarithm of every continuous real
  character on exponentials is `B(Z, ·)` for some `Z ∈ 𝔞_G` (`exists_characterLog_trace`). So
  every `Y ∈ 𝔤` is `Z + (Y - Z)` with `Z ∈ 𝔞_G` and `Y - Z ∈ R.lieZeroGroup`.
* `eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup`: for groups of inner type,
  `𝔞_G ∩ R.lieZeroGroup = 0` (parts (o) and (ii) of `SplitComponentProductStatement`).
* For groups of inner type, with `R₀ = R.zeroReductive hR`: `R₀.lieAlgebra` consists of the
  elements of `R.lieZeroGroup` (`mem_lieAlgebra_zeroReductive`); `zeroLieInclusion` is the
  inclusion `R₀.lieAlgebra → R.lieAlgebra` as a Lie algebra morphism; and
  `coe_exp_zeroReductive` says that the exponential of `R₀` is that of `R`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## The trace-form complement of `𝔞_G` -/

/-- The positive trace form `involutionTraceForm R.dagger` restricted to `R.lieAlgebra`. -/
def lieTraceBilinForm : LinearMap.BilinForm ℝ R.lieAlgebra :=
  (involutionTraceForm R.dagger).restrict R.lieAlgebra.toSubmodule

theorem lieTraceBilinForm_apply (X Y : R.lieAlgebra) :
    R.lieTraceBilinForm X Y = involutionTraceForm R.dagger (X : 𝔸) (Y : 𝔸) :=
  rfl

theorem lieTraceBilinForm_isRefl : R.lieTraceBilinForm.IsRefl := fun X Y h => by
  rw [lieTraceBilinForm_apply, involutionTraceForm_comm]
  exact h

/-- `𝔞_G` and its orthogonal complement for the positive trace form are complementary. -/
theorem isCompl_lieSplitComponent_orthogonal :
    IsCompl R.lieSplitComponent (R.lieTraceBilinForm.orthogonal R.lieSplitComponent) := by
  rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint R.lieTraceBilinForm_isRefl,
    Submodule.disjoint_def]
  intro X hX hXo
  by_contra hne
  have hx : (X : 𝔸) ≠ 0 := fun h => hne (Subtype.ext h)
  have hpos := involutionTraceForm_self_pos R.dagger_isPositive hx
  have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp hXo) X hX
  rw [lieTraceBilinForm_apply] at h
  linarith

/-- **The orthogonal complement of `𝔞_G` lies in the Lie algebra of `⁰G`**: if `B(Z, X) = 0`
for every `Z ∈ 𝔞_G`, then every continuous real character has absolute value `1` on
`exp (t X)`. -/
theorem orthogonal_lieSplitComponent_le_lieZeroGroup :
    R.lieTraceBilinForm.orthogonal R.lieSplitComponent ≤ R.lieZeroGroup := by
  intro X hX
  rw [R.mem_lieZeroGroup_iff_exp, R.mem_zeroGroup_iff_abs]
  intro χ hχ
  obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace χ hχ
  apply (characterLog_eq_zero_iff χ _).mp
  rw [hZ]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hX) Z Z.property

/-- **The projection `𝔤 → 𝔞_G`** along the trace-form orthogonal complement of `𝔞_G`. -/
def lieSplitProjection : R.lieAlgebra →ₗ[ℝ] R.lieSplitComponent :=
  Submodule.projectionOnto _ _ R.isCompl_lieSplitComponent_orthogonal

/-- **`𝔤 = 𝔞_G + ⁰𝔤`**: `Y - lieSplitProjection Y` lies in the Lie algebra of `⁰G`. -/
theorem sub_lieSplitProjection_mem_lieZeroGroup (Y : R.lieAlgebra) :
    Y - (R.lieSplitProjection Y : R.lieAlgebra) ∈ R.lieZeroGroup := by
  apply R.orthogonal_lieSplitComponent_le_lieZeroGroup
  have h := Submodule.projection_add_projection_eq_self
    R.isCompl_lieSplitComponent_orthogonal Y
  simp only [Submodule.projection, LinearMap.comp_apply, Submodule.subtype_apply] at h
  have h' : Y - (R.lieSplitProjection Y : R.lieAlgebra) =
      ((Submodule.projectionOnto _ _ R.isCompl_lieSplitComponent_orthogonal.symm Y :
        R.lieTraceBilinForm.orthogonal R.lieSplitComponent) : R.lieAlgebra) := by
    rw [sub_eq_iff_eq_add']
    exact h.symm
  rw [h']
  exact Submodule.coe_mem _

/-! ## Groups of inner type -/

variable (hR : R.IsInnerType)

include hR in
/-- **`𝔞_G ∩ ⁰𝔤 = 0`** for groups of inner type: if `Y ∈ 𝔞_G` and `exp Y ∈ ⁰G`, then `Y = 0`
(parts (o) and (ii) of `SplitComponentProductStatement` for an integral weight basis of
`𝔞_G`). -/
theorem eq_zero_of_mem_lieSplitComponent_of_exp_mem {Y : R.lieAlgebra}
    (hY : Y ∈ R.lieSplitComponent) (h : R.exp Y ∈ R.zeroGroup) : Y = 0 := by
  have hP := splitComponentProduct 𝔸 G R
  obtain ⟨d, b, hb⟩ := hP.2.1.1
  have hhull := ((hP.2.2 hR).2 d b hb).1 (R.exp Y)
  exact (hP.2.1.2 d b hb).2.2.2.2.2.2 Y hY (hhull.mp h)

include hR in
theorem eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup {Y : R.lieAlgebra}
    (hY : Y ∈ R.lieSplitComponent) (h : Y ∈ R.lieZeroGroup) : Y = 0 :=
  R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hR hY ((R.mem_lieZeroGroup_iff_exp Y).mp h)

/-- **The Lie algebra of `⁰G`**: `X ∈ (R.zeroReductive hR).lieAlgebra` if and only if
`X ∈ R.lieAlgebra` and `X ∈ R.lieZeroGroup`. -/
theorem mem_lieAlgebra_zeroReductive {X : 𝔸} :
    X ∈ (R.zeroReductive hR).lieAlgebra ↔
      ∃ h : X ∈ R.lieAlgebra, (⟨X, h⟩ : R.lieAlgebra) ∈ R.lieZeroGroup := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  rw [mem_lieAlgebra]
  constructor
  · intro h
    have hX : X ∈ R.lieAlgebra := R.mem_lieAlgebra.mpr fun t => by
      obtain ⟨g, hg⟩ := h t
      exact ⟨g, hg⟩
    refine ⟨hX, fun t => ?_⟩
    obtain ⟨g, hg⟩ := h t
    have he : R.exp (t • ⟨X, hX⟩) = g := by
      apply R.toUnits_injective
      apply Units.ext
      rw [coe_toUnits_exp]
      exact hg.symm
    rw [he]
    exact g.property
  · rintro ⟨hX, h⟩ t
    refine ⟨⟨R.exp (t • ⟨X, hX⟩), h t⟩, ?_⟩
    show ((R.toUnits (R.exp (t • ⟨X, hX⟩)) : 𝔸ˣ) : 𝔸) = _
    exact R.coe_toUnits_exp _

theorem lieAlgebra_zeroReductive_le : (R.zeroReductive hR).lieAlgebra ≤ R.lieAlgebra :=
  fun _ hX => ((R.mem_lieAlgebra_zeroReductive hR).mp hX).1

/-- **The inclusion `⁰𝔤 → 𝔤`** as a morphism of real Lie algebras. -/
def zeroLieInclusion : (R.zeroReductive hR).lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion (R.lieAlgebra_zeroReductive_le hR)

@[simp] theorem coe_zeroLieInclusion (Y : (R.zeroReductive hR).lieAlgebra) :
    ((R.zeroLieInclusion hR Y : R.lieAlgebra) : 𝔸) = Y :=
  rfl

theorem zeroLieInclusion_injective : Function.Injective (R.zeroLieInclusion hR) :=
  fun _ _ h => Subtype.ext (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) h)

theorem zeroLieInclusion_mem_lieZeroGroup (Y : (R.zeroReductive hR).lieAlgebra) :
    R.zeroLieInclusion hR Y ∈ R.lieZeroGroup :=
  ((R.mem_lieAlgebra_zeroReductive hR).mp Y.property).2

/-- Every element of `R.lieZeroGroup` comes from `⁰𝔤`. -/
theorem exists_zeroLieInclusion_eq {X : R.lieAlgebra} (hX : X ∈ R.lieZeroGroup) :
    ∃ Y : (R.zeroReductive hR).lieAlgebra, R.zeroLieInclusion hR Y = X :=
  ⟨⟨X, (R.mem_lieAlgebra_zeroReductive hR).mpr ⟨X.property, hX⟩⟩, rfl⟩

/-- **The exponential of `⁰G`** is that of `G`. -/
theorem coe_exp_zeroReductive (Y : (R.zeroReductive hR).lieAlgebra) :
    ((R.zeroReductive hR).exp Y : G) = R.exp (R.zeroLieInclusion hR Y) := by
  let := moduleNormedRing 𝔸
  apply R.toUnits_injective
  apply Units.ext
  have h := (R.zeroReductive hR).coe_toUnits_exp Y
  rw [zeroReductive_toUnits_apply] at h
  rw [h, coe_toUnits_exp]
  rfl

/-- **`𝔤 = ⁰𝔤 + 𝔞_G`** in terms of `⁰𝔤`: every `Y ∈ 𝔤` is `ι Y₀ + Z` with `Y₀ ∈ ⁰𝔤` and
`Z ∈ 𝔞_G`. -/
def lieZeroProjection : R.lieAlgebra →ₗ[ℝ] (R.zeroReductive hR).lieAlgebra where
  toFun Y := ⟨(Y - (R.lieSplitProjection Y : R.lieAlgebra) : R.lieAlgebra),
    (R.mem_lieAlgebra_zeroReductive hR).mpr
      ⟨Submodule.coe_mem _, R.sub_lieSplitProjection_mem_lieZeroGroup Y⟩⟩
  map_add' Y Y' := by
    apply Subtype.ext
    change (((Y + Y') - (R.lieSplitProjection (Y + Y') : R.lieAlgebra) : R.lieAlgebra) : 𝔸) =
      ((Y - (R.lieSplitProjection Y : R.lieAlgebra) : R.lieAlgebra) : 𝔸) +
        ((Y' - (R.lieSplitProjection Y' : R.lieAlgebra) : R.lieAlgebra) : 𝔸)
    rw [map_add, Submodule.coe_add]
    simp only [AddSubgroupClass.coe_sub, AddMemClass.coe_add]
    abel
  map_smul' c Y := by
    apply Subtype.ext
    change (((c • Y) - (R.lieSplitProjection (c • Y) : R.lieAlgebra) : R.lieAlgebra) : 𝔸) =
      c • ((Y - (R.lieSplitProjection Y : R.lieAlgebra) : R.lieAlgebra) : 𝔸)
    rw [map_smul, Submodule.coe_smul, ← smul_sub]
    rfl

theorem zeroLieInclusion_lieZeroProjection_add (Y : R.lieAlgebra) :
    R.zeroLieInclusion hR (R.lieZeroProjection hR Y) + (R.lieSplitProjection Y : R.lieAlgebra) =
      Y := by
  apply Subtype.ext
  change ((Y - (R.lieSplitProjection Y : R.lieAlgebra) : R.lieAlgebra) : 𝔸) +
    ((R.lieSplitProjection Y : R.lieAlgebra) : 𝔸) = Y
  rw [← AddMemClass.coe_add, sub_add_cancel]

end Langlands.RealReductive.RealReductiveGroup
