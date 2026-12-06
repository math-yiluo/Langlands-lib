import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion
import Langlands.Representation.RealReductive.Basic
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The Lie algebra, exponential charts and Cartan eigenspaces of a linear real reductive group

Following Wallach, *Real Reductive Groups I* (1988), §2.1.1 (printed p. 42), the Lie algebra
of a real reductive group `G` is identified with that of its group of real points, and the
Cartan involution acts on it by `θ(X) = -X*`; §2.1.4 (printed p. 43) splits it into the
`+1`- and `-1`-eigenspaces `𝔨` and `𝔭` of `θ`. For a linear real reductive group
`R : RealReductiveGroup 𝔸 G` this module defines:

* `moduleNormedRing 𝔸`, `moduleNormedAlgebra 𝔸`: a normed real algebra structure on `𝔸`
  (operator norm of the left regular representation) whose topology is the given module
  topology of `𝔸`;
* `R.lieAlgebra : LieSubalgebra ℝ 𝔸`: the Lie algebra `{X | ∀ t, exp (t X) ∈ toUnits G}` of the
  closed subgroup `R.toUnits.range` of `𝔸ˣ`, with the commutator bracket;
* `R.expChartedSpace`, `R.exp`: the exponential charts of `G` (for its own topology) and its
  exponential map, transported from those of the image of `G` in `𝔸ˣ` by `R.rangeEquiv`;
  `R.isManifold` and `R.lieGroup` make `G` a Lie group for these charts, and
  `R.toUnits_exp` compares `R.exp` with the exponential of `𝔸ˣ`;
* `R.lieCartan` (`X ↦ -X†`), `R.realKAlgebra` (`X† = -X`), `R.pSpace` (`X† = X`) and the
  decomposition `R.isCompl_realKAlgebra_pSpace`;
* `R.complexLieAlgebra := ℂ ⊗[ℝ] R.lieAlgebra`, its complex Lie subalgebra `R.kAlgebra` (the
  complex span of `R.realKAlgebra`), and `R.envelopingCenter`, the centre of the universal
  enveloping algebra of `R.complexLieAlgebra`.

The structures on `𝔸`, `G` and the image of `G` are definitions, not instances. This module
does not prove that `R.realKAlgebra` is the Lie algebra of `R.maximalCompact`.
-/

noncomputable section

open Set Filter Topology
open scoped TensorProduct Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ## A normed algebra structure inducing the module topology -/

section Normed

variable (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

/-- The left regular representation of `𝔸` on itself, in the matrices of the basis
`Module.finBasis ℝ 𝔸`. -/
abbrev regularMatrix :
    𝔸 →ₐ[ℝ] Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℝ :=
  Algebra.leftMulMatrix (Module.finBasis ℝ 𝔸)

/-- The operator norm of the left regular representation, with its own metric topology. -/
@[instance_reducible]
def regularNormedRing : NormedRing 𝔸 :=
  letI := Matrix.linftyOpNormedRing (n := Fin (Module.finrank ℝ 𝔸)) (α := ℝ)
  NormedRing.induced 𝔸 _ (regularMatrix 𝔸) (Algebra.leftMulMatrix_injective _)

/-- The norm of `regularNormedRing` is compatible with the real scalars. -/
@[instance_reducible]
def regularNormedAlgebra : @NormedAlgebra ℝ 𝔸 _ (regularNormedRing 𝔸).toSeminormedRing :=
  letI := Matrix.linftyOpNormedRing (n := Fin (Module.finrank ℝ 𝔸)) (α := ℝ)
  letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin (Module.finrank ℝ 𝔸)) (α := ℝ)
  letI := regularNormedRing 𝔸
  { (inferInstance : Algebra ℝ 𝔸) with
    norm_smul_le := fun r x => by
      show ‖regularMatrix 𝔸 (r • x)‖ ≤ ‖r‖ * ‖regularMatrix 𝔸 x‖
      rw [map_smul]
      exact norm_smul_le r _ }

omit [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] in
/-- On a finite-dimensional real normed space, the norm topology is the module topology. -/
theorem topologicalSpace_eq_moduleTopology_of_normed (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (inferInstance : TopologicalSpace E) = moduleTopology ℝ E :=
  haveI := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  eq_moduleTopology ℝ E

variable [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]

/-- The metric topology of `regularNormedRing` is the module topology of `𝔸`. -/
theorem topology_eq_regular :
    ‹TopologicalSpace 𝔸› =
      (regularNormedRing 𝔸).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  have h₁ := eq_moduleTopology ℝ 𝔸
  have h₂ := @topologicalSpace_eq_moduleTopology_of_normed 𝔸
    (@NonUnitalNormedRing.toNormedAddCommGroup 𝔸 (regularNormedRing 𝔸).toNonUnitalNormedRing)
    (@NormedAlgebra.toNormedSpace ℝ 𝔸 _ (regularNormedRing 𝔸).toSeminormedRing
      (regularNormedAlgebra 𝔸))
    (by exact ‹FiniteDimensional ℝ 𝔸›)
  exact h₁.trans h₂.symm

/-- **The normed ring structure of `𝔸`**: the norm is the operator norm of the left regular
representation in the basis `Module.finBasis ℝ 𝔸` (with the sup norm on coordinates), and the
topology of the metric is, by definition, the given module topology of `𝔸`. -/
@[instance_reducible]
def moduleNormedRing : NormedRing 𝔸 :=
  { regularNormedRing 𝔸 with
    toMetricSpace :=
      (regularNormedRing 𝔸).toMetricSpace.replaceTopology (topology_eq_regular 𝔸) }

/-- **The normed real algebra structure of `𝔸`** (`moduleNormedRing` with the given real
scalars). -/
@[instance_reducible]
def moduleNormedAlgebra : @NormedAlgebra ℝ 𝔸 _ (moduleNormedRing 𝔸).toSeminormedRing :=
  letI := moduleNormedRing 𝔸
  { (inferInstance : Algebra ℝ 𝔸) with
    norm_smul_le := (regularNormedAlgebra 𝔸).norm_smul_le }

/-- The topology of `moduleNormedRing` is the given topology of `𝔸`. -/
theorem moduleNormedRing_topology :
    (moduleNormedRing 𝔸).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace 𝔸› :=
  rfl

/-- The norm of `moduleNormedRing` is the operator norm of the regular representation. -/
theorem moduleNormedRing_norm (a : 𝔸) :
    @Norm.norm 𝔸 (moduleNormedRing 𝔸).toNorm a =
      @Norm.norm _ (Matrix.linftyOpNormedRing (n := Fin (Module.finrank ℝ 𝔸)) (α := ℝ)).toNorm
        (regularMatrix 𝔸 a) :=
  rfl

/-- `𝔸` is complete for `moduleNormedRing`. -/
theorem moduleNormedRing_completeSpace :
    @CompleteSpace 𝔸 (moduleNormedRing 𝔸).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  FiniteDimensional.complete ℝ 𝔸

end Normed

/-! ## The Lie algebra of a closed linear group is closed under commutators -/

section ClosedLie

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸]

/-- The Lie algebra `lieSubmodule K hK` of a closed subgroup `K` of `𝔸ˣ` is closed under the
commutator: `t ↦ exp (t X) Y exp (-t X)` stays in it and has derivative `X Y - Y X` at `0`. -/
theorem mul_sub_mul_mem_lieSubmodule {K : Subgroup 𝔸ˣ} (hK : IsClosed (K : Set 𝔸ˣ)) {X Y : 𝔸}
    (hX : X ∈ lieSubmodule K hK) (hY : Y ∈ lieSubmodule K hK) :
    X * Y - Y * X ∈ lieSubmodule K hK := by
  set h := isExpLieAlgebra_of_isClosed K hK
  set 𝔤 := lieSubmodule K hK
  let c : ℝ → 𝔸 := fun t => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))
  have hc : ∀ t, c t ∈ 𝔤 := fun t => by
    have hm := (h.adjoint (h.expG ⟨t • X, 𝔤.smul_mem t hX⟩) ⟨Y, hY⟩).2
    rw [IsExpLieAlgebra.adjoint_val] at hm
    convert hm using 1
    simp only [c, IsExpLieAlgebra.expG]
    rw [coe_expUnit_inv, coe_expUnit, smul_neg]
  have hd : HasDerivAt c (X * Y - Y * X) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0
    have h3 := (h1.mul_const Y).mul h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h3
    convert h3 using 1
    noncomm_ring
  have hcl : IsClosed (𝔤 : Set 𝔸) := Submodule.closed_of_finiteDimensional 𝔤
  refine hcl.mem_of_tendsto hd.tendsto_slope_zero (Eventually.of_forall fun t => ?_)
  exact 𝔤.smul_mem _ (𝔤.sub_mem (hc _) (hc _))

end ClosedLie

/-! ## The Lie algebra, the exponential charts and the exponential map -/

section Lie

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- **The Lie algebra of a linear real reductive group** (Wallach 1988, 2.1.1): the Lie algebra
`{X ∈ 𝔸 | exp (t X) ∈ toUnits G for every real t}` of the closed subgroup `R.toUnits.range` of
`𝔸ˣ` (`Langlands.LinearLieGroup.lieSubmodule`, for the norm `moduleNormedRing`), with the
commutator bracket `⁅X, Y⁆ = X Y - Y X` of `𝔸`. -/
def lieAlgebra : LieSubalgebra ℝ 𝔸 :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  { toSubmodule := lieSubmodule R.toUnits.range R.isClosed_range
    lie_mem' := fun {X Y} hX hY => by
      rw [LieRing.of_associative_ring_bracket]
      exact mul_sub_mul_mem_lieSubmodule R.isClosed_range hX hY }

/-- The underlying subspace of `R.lieAlgebra` is `lieSubmodule` of the image of `G`. -/
theorem lieAlgebra_toSubmodule :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    haveI := moduleNormedRing_completeSpace 𝔸
    R.lieAlgebra.toSubmodule = lieSubmodule R.toUnits.range R.isClosed_range :=
  rfl

/-- `X ∈ R.lieAlgebra` if and only if `exp (t X)` lies in the image of `G` for every real `t`. -/
theorem mem_lieAlgebra {X : 𝔸} :
    letI := moduleNormedRing 𝔸
    X ∈ R.lieAlgebra ↔ ∀ t : ℝ, ∃ g : G, ((R.toUnits g : 𝔸ˣ) : 𝔸) = NormedSpace.exp (t • X) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  change X ∈ lieSubmodule R.toUnits.range R.isClosed_range ↔ _
  rw [mem_lieSubmodule]
  refine forall_congr' fun t => exists_congr fun g => ?_
  rw [Units.ext_iff, coe_expUnit]

/-- **The closed-subgroup theorem for `G`**: the image of `G` in `𝔸ˣ` has the exponential Lie
algebra `R.lieAlgebra` (`Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed`). -/
theorem isExpLieAlgebra :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    haveI := moduleNormedRing_completeSpace 𝔸
    IsExpLieAlgebra R.toUnits.range R.lieAlgebra.toSubmodule :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  isExpLieAlgebra_of_isClosed _ R.isClosed_range

/-- `toUnits` is an isomorphism of topological groups from `G` onto its image in `𝔸ˣ`. -/
def rangeEquiv : G ≃ₜ* R.toUnits.range :=
  letI := moduleNormedRing 𝔸
  Langlands.LinearLieGroup.rangeHomeomorph R.isClosedEmbedding

/-- `rangeEquiv` is `toUnits`. -/
@[simp] theorem coe_rangeEquiv (g : G) :
    ((R.rangeEquiv g : R.toUnits.range) : 𝔸ˣ) = R.toUnits g :=
  rfl

/-- `toUnits` inverts `rangeEquiv.symm`. -/
@[simp] theorem toUnits_rangeEquiv_symm (k : R.toUnits.range) :
    R.toUnits (R.rangeEquiv.symm k) = k :=
  congrArg Subtype.val (R.rangeEquiv.apply_symm_apply k)

/-- The exponential charts `IsExpLieAlgebra.chartedSpace` of the image of `G` in `𝔸ˣ`, modelled
on `R.lieAlgebra`. A definition, not an instance. -/
@[instance_reducible]
def rangeChartedSpace : ChartedSpace R.lieAlgebra R.toUnits.range :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  R.isExpLieAlgebra.chartedSpace

/-- The image of `G` is a `C^n` manifold for its exponential charts. -/
theorem rangeIsManifold (n : WithTop ℕ∞) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.rangeChartedSpace
    IsManifold 𝓘(ℝ, R.lieAlgebra) n R.toUnits.range :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  R.isExpLieAlgebra.isManifold n

/-- The image of `G` is a `C^n` Lie group for its exponential charts. -/
theorem rangeLieGroup (n : WithTop ℕ∞) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.rangeChartedSpace
    LieGroup 𝓘(ℝ, R.lieAlgebra) n R.toUnits.range :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  R.isExpLieAlgebra.lieGroup n

/-- The exponential chart of `G` at `g`: `rangeEquiv` followed by the exponential chart of the
image of `G` at `toUnits g`. -/
def expChart (g : G) : OpenPartialHomeomorph G R.lieAlgebra :=
  R.rangeEquiv.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (letI := R.rangeChartedSpace; chartAt R.lieAlgebra (R.rangeEquiv g))

/-- **The exponential charts of `G`** (Wallach 1988, 2.1.1): the charted space on `G` (with its
own topology) modelled on `R.lieAlgebra` whose chart at `g` is `expChart g`, with inverse
`X ↦ g exp X` (`expChart_symm_apply`). A definition, not an instance: install it with
`letI := R.expChartedSpace`. -/
@[instance_reducible]
def expChartedSpace : ChartedSpace R.lieAlgebra G where
  atlas := range R.expChart
  chartAt := R.expChart
  mem_chart_source g := by
    let := R.rangeChartedSpace
    simp only [expChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_preimage]
    exact mem_chart_source _ _
  chart_mem_atlas g := mem_range_self g

/-- The transport of an exponential chart of the image back to the image is the chart itself. -/
theorem rangeEquiv_symm_trans_trans (c : OpenPartialHomeomorph R.toUnits.range R.lieAlgebra) :
    R.rangeEquiv.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ
      (R.rangeEquiv.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c) = c := by
  rw [← OpenPartialHomeomorph.trans_assoc, ← Homeomorph.symm_toOpenPartialHomeomorph,
    ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
    Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_trans]

/-- **`G` is a `C^n` manifold** for its exponential charts: the transition maps are those of the
exponential charts of the image of `G`. -/
theorem isManifold (n : WithTop ℕ∞) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    IsManifold 𝓘(ℝ, R.lieAlgebra) n G := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.rangeChartedSpace
  let := R.expChartedSpace
  have := R.rangeIsManifold n
  refine { compatible := ?_ }
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
  simp only [expChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc, rangeEquiv_symm_trans_trans]
  exact StructureGroupoid.compatible (contDiffGroupoid n 𝓘(ℝ, R.lieAlgebra))
    (chart_mem_atlas _ _) (chart_mem_atlas _ _)

/-- `rangeEquiv` and its inverse are `C^n` for the exponential charts: `G` and its image are
diffeomorphic. -/
theorem contMDiff_rangeEquiv_and_symm (n : WithTop ℕ∞) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.rangeChartedSpace
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) n R.rangeEquiv ∧
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) n R.rangeEquiv.symm := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.rangeChartedSpace
  let := R.expChartedSpace
  have := R.rangeIsManifold n
  have := R.isManifold n
  constructor
  · intro x
    set c := chartAt R.lieAlgebra (R.rangeEquiv x) with hc
    have h1 : ContMDiffOn 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) n (chartAt R.lieAlgebra x)
        (chartAt R.lieAlgebra x).source := contMDiffOn_chart
    have h2 : ContMDiffOn 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) n c.symm c.target :=
      contMDiffOn_chart_symm
    have hs : (chartAt R.lieAlgebra x).source = R.rangeEquiv ⁻¹' c.source := by
      change (R.expChart x).source = _
      ext y
      exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    have h3 := h2.comp h1 (fun y hy => by
      rw [hs] at hy
      exact c.map_source hy)
    have hx : (chartAt R.lieAlgebra x).source ∈ 𝓝 x :=
      (chartAt R.lieAlgebra x).open_source.mem_nhds (mem_chart_source _ x)
    refine (h3.contMDiffAt hx).congr_of_eventuallyEq ?_
    filter_upwards [hx] with y hy
    rw [hs] at hy
    exact (c.left_inv hy).symm
  · intro k
    obtain ⟨x, rfl⟩ := R.rangeEquiv.surjective k
    set c := chartAt R.lieAlgebra (R.rangeEquiv x) with hc
    have h1 : ContMDiffOn 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) n c c.source := contMDiffOn_chart
    have h2 : ContMDiffOn 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) n (chartAt R.lieAlgebra x).symm
        (chartAt R.lieAlgebra x).target := contMDiffOn_chart_symm
    have ht : (chartAt R.lieAlgebra x).target = c.target := by
      change (R.expChart x).target = _
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    have h3 := h2.comp h1 (fun y hy => by
      rw [ht]
      exact c.map_source hy)
    have hx : c.source ∈ 𝓝 (R.rangeEquiv x) := c.open_source.mem_nhds (mem_chart_source _ _)
    refine (h3.contMDiffAt hx).congr_of_eventuallyEq ?_
    filter_upwards [hx] with y hy
    change R.rangeEquiv.symm y = R.rangeEquiv.symm (c.symm (c y))
    rw [c.left_inv hy]

/-- **`G` is a Lie group** for its exponential charts (`C^n` for every `n`, in particular smooth):
multiplication and inversion are those of the image of `G`, transported by `rangeEquiv`. -/
theorem lieGroup (n : WithTop ℕ∞) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    LieGroup 𝓘(ℝ, R.lieAlgebra) n G := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.rangeChartedSpace
  let := R.expChartedSpace
  have := R.rangeLieGroup n
  obtain ⟨h1, h2⟩ := R.contMDiff_rangeEquiv_and_symm n
  refine { toIsManifold := R.isManifold n, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have e : (fun p : G × G => p.1 * p.2) = R.rangeEquiv.symm ∘
        (fun p : R.toUnits.range × R.toUnits.range => p.1 * p.2) ∘
          Prod.map R.rangeEquiv R.rangeEquiv := by
      funext p
      simp
    rw [e]
    exact h2.comp ((contMDiff_mul 𝓘(ℝ, R.lieAlgebra) n).comp (h1.prodMap h1))
  · have e : (fun a : G => a⁻¹) = R.rangeEquiv.symm ∘ (fun k : R.toUnits.range => k⁻¹) ∘
        R.rangeEquiv := by
      funext a
      simp
    rw [e]
    exact h2.comp ((contMDiff_inv 𝓘(ℝ, R.lieAlgebra) n).comp h1)

/-- **The exponential map of `G`** (Wallach 1988, 2.1.1): `X ↦ exp X`, the exponential of the
image of `G`, read in `G` through `rangeEquiv`. -/
def exp (X : R.lieAlgebra) : G :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  R.rangeEquiv.symm (R.isExpLieAlgebra.expG X)

/-- `toUnits (exp X)` is the exponential `expUnit 𝔸 X` of the units of `𝔸`. -/
@[simp] theorem toUnits_exp (X : R.lieAlgebra) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    haveI := moduleNormedRing_completeSpace 𝔸
    R.toUnits (R.exp X) = expUnit 𝔸 X := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  simp only [exp, toUnits_rangeEquiv_symm]
  rfl

/-- The value of `toUnits (exp X)` in `𝔸` is the exponential of `X` in `𝔸`. -/
@[simp] theorem coe_toUnits_exp (X : R.lieAlgebra) :
    letI := moduleNormedRing 𝔸
    ((R.toUnits (R.exp X) : 𝔸ˣ) : 𝔸) = NormedSpace.exp (X : 𝔸) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  rw [toUnits_exp, coe_expUnit]

/-- The exponential map of `G` is continuous. -/
theorem continuous_exp : Continuous R.exp := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  exact R.rangeEquiv.symm.continuous.comp R.isExpLieAlgebra.continuous_expG

/-- The inverse of the exponential chart at `g` is `X ↦ g exp X`. -/
theorem expChart_symm_apply (g : G) (X : R.lieAlgebra) :
    (R.expChart g).symm X = g * R.exp X := by
  apply R.isEmbedding.injective
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have e : (R.expChart g).symm X =
      R.rangeEquiv.symm (R.rangeEquiv g * R.isExpLieAlgebra.expG X) := rfl
  rw [e, toUnits_rangeEquiv_symm, map_mul, toUnits_exp, Subgroup.coe_mul, coe_rangeEquiv]
  rfl

end RealReductiveGroup

end Lie


/-! ## Algebra involutions and the exponential -/

section Involution

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
/-- An algebra involution preserves powers: `τ (x ^ n) = (τ x) ^ n`. -/
theorem involution_apply_pow (τ : AlgebraInvolution ℝ 𝔸) (x : 𝔸) (n : ℕ) :
    τ (x ^ n) = τ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, τ.apply_mul, ih, pow_succ']

/-- An algebra involution commutes with the exponential: `τ (exp x) = exp (τ x)`, termwise in the
exponential series. -/
theorem involution_apply_exp (τ : AlgebraInvolution ℝ 𝔸) (x : 𝔸) :
    τ (NormedSpace.exp x) = NormedSpace.exp (τ x) := by
  let T : 𝔸 →L[ℝ] 𝔸 := ⟨τ.linear, τ.linear.continuous_of_finiteDimensional⟩
  have h1 := (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).hasSum.mapL T
  have h2 := (NormedSpace.expSeries_summable' (𝕂 := ℝ) (τ x)).hasSum
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  refine h1.unique ?_
  convert h2 using 2 with n
  change τ (_ • x ^ n) = _
  rw [τ.apply_smul, involution_apply_pow]

end Involution

/-! ## The Cartan decomposition of the Lie algebra and the complexification -/

section Cartan

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- `R.lieAlgebra` is stable under `†`: if `exp (t X)` lies in the image of `G` for every `t`,
so does `exp (t X†) = (exp (t X))†`, by `dagger_mem_range`. -/
theorem dagger_mem_lieAlgebra {X : 𝔸} (hX : X ∈ R.lieAlgebra) : R.dagger X ∈ R.lieAlgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  rw [mem_lieAlgebra] at hX ⊢
  intro t
  obtain ⟨g, hg⟩ := hX t
  obtain ⟨g', hg'⟩ := R.dagger_mem_range g
  refine ⟨g', ?_⟩
  rw [hg', AlgebraInvolution.units_val, hg, involution_apply_exp, AlgebraInvolution.apply_smul]

/-- `†` restricted to `R.lieAlgebra`. -/
def daggerLie : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra where
  toFun X := ⟨R.dagger X, R.dagger_mem_lieAlgebra X.2⟩
  map_add' X Y := Subtype.ext (R.dagger.apply_add X Y)
  map_smul' c X := Subtype.ext (R.dagger.apply_smul c X)

/-- `daggerLie` is `†`. -/
@[simp] theorem coe_daggerLie (X : R.lieAlgebra) :
    ((R.daggerLie X : R.lieAlgebra) : 𝔸) = R.dagger X :=
  rfl

/-- **The differential of the Cartan involution** on `R.lieAlgebra` (Wallach 1988, 2.1.4):
`X ↦ -X†`. -/
def lieCartan : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra := -R.daggerLie

/-- `lieCartan X = -X†`. -/
@[simp] theorem coe_lieCartan (X : R.lieAlgebra) :
    ((R.lieCartan X : R.lieAlgebra) : 𝔸) = -R.dagger X :=
  rfl

/-- **The real Lie algebra `𝔨₀`** (Wallach 1988, 2.1.4): the `†`-skew elements `X† = -X` of
`R.lieAlgebra`, the `+1`-eigenspace of `lieCartan`. It is closed under the commutator, since
`(X Y - Y X)† = Y† X† - X† Y†`. -/
def realKAlgebra : LieSubalgebra ℝ R.lieAlgebra where
  carrier := {X | R.dagger (X : 𝔸) = -(X : 𝔸)}
  add_mem' {X Y} hX hY := by
    change R.dagger ((X : 𝔸) + Y) = -((X : 𝔸) + Y)
    rw [R.dagger.apply_add, hX, hY, neg_add]
  zero_mem' := by
    change R.dagger (0 : 𝔸) = -(0 : 𝔸)
    rw [R.dagger.apply_zero, neg_zero]
  smul_mem' c X hX := by
    change R.dagger (c • (X : 𝔸)) = -(c • (X : 𝔸))
    rw [R.dagger.apply_smul, hX, smul_neg]
  lie_mem' {X Y} hX hY := by
    change R.dagger (X : 𝔸) = -(X : 𝔸) at hX
    change R.dagger (Y : 𝔸) = -(Y : 𝔸) at hY
    change R.dagger ((X : 𝔸) * Y - Y * X) = -((X : 𝔸) * Y - Y * X)
    rw [R.dagger.linear.map_sub]
    change R.dagger ((X : 𝔸) * Y) - R.dagger ((Y : 𝔸) * X) = _
    rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, hX, hY]
    noncomm_ring

/-- `X ∈ realKAlgebra` if and only if `X† = -X`. -/
theorem mem_realKAlgebra {X : R.lieAlgebra} :
    X ∈ R.realKAlgebra ↔ R.dagger (X : 𝔸) = -(X : 𝔸) :=
  Iff.rfl

/-- **The space `𝔭`** (Wallach 1988, 2.1.4): the `†`-symmetric elements `X† = X` of
`R.lieAlgebra`, the `-1`-eigenspace of `lieCartan`. -/
def pSpace : Submodule ℝ R.lieAlgebra where
  carrier := {X | R.dagger (X : 𝔸) = X}
  add_mem' {X Y} hX hY := by
    change R.dagger ((X : 𝔸) + Y) = (X : 𝔸) + Y
    rw [R.dagger.apply_add, hX, hY]
  zero_mem' := by
    change R.dagger (0 : 𝔸) = 0
    rw [R.dagger.apply_zero]
  smul_mem' c X hX := by
    change R.dagger (c • (X : 𝔸)) = c • (X : 𝔸)
    rw [R.dagger.apply_smul, hX]

/-- `X ∈ pSpace` if and only if `X† = X`. -/
theorem mem_pSpace {X : R.lieAlgebra} : X ∈ R.pSpace ↔ R.dagger (X : 𝔸) = X :=
  Iff.rfl

/-- `𝔨₀` is the `+1`-eigenspace of `lieCartan`. -/
theorem mem_realKAlgebra_iff_lieCartan {X : R.lieAlgebra} :
    X ∈ R.realKAlgebra ↔ R.lieCartan X = X := by
  rw [mem_realKAlgebra, Subtype.ext_iff, coe_lieCartan, neg_eq_iff_eq_neg]

/-- `𝔭` is the `-1`-eigenspace of `lieCartan`. -/
theorem mem_pSpace_iff_lieCartan {X : R.lieAlgebra} : X ∈ R.pSpace ↔ R.lieCartan X = -X := by
  rw [mem_pSpace, Subtype.ext_iff, coe_lieCartan]
  exact neg_inj.symm

/-- **The Cartan decomposition** `𝔤 = 𝔨₀ ⊕ 𝔭` (Wallach 1988, 2.1.4): every `X` is
`(X - X†)/2 + (X + X†)/2`, and an element with `X† = -X = X` vanishes. -/
theorem isCompl_realKAlgebra_pSpace : IsCompl R.realKAlgebra.toSubmodule R.pSpace := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X hk hp
    rw [LieSubalgebra.mem_toSubmodule, mem_realKAlgebra] at hk
    rw [mem_pSpace] at hp
    apply Subtype.ext
    have h2 : (2 : ℝ) • (X : 𝔸) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hp]
      rw [hk, neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℝ) • (X - R.daggerLie X), ?_, (1 / 2 : ℝ) • (X + R.daggerLie X), ?_, ?_⟩
    · rw [LieSubalgebra.mem_toSubmodule, mem_realKAlgebra]
      change R.dagger ((1 / 2 : ℝ) • ((X : 𝔸) - R.dagger X)) = -((1 / 2 : ℝ) • ((X : 𝔸) - R.dagger X))
      rw [R.dagger.apply_smul, R.dagger.linear.map_sub]
      change (1 / 2 : ℝ) • (R.dagger (X : 𝔸) - R.dagger (R.dagger X)) = _
      rw [R.dagger.apply_apply, ← smul_neg, neg_sub]
    · rw [mem_pSpace]
      change R.dagger ((1 / 2 : ℝ) • ((X : 𝔸) + R.dagger X)) = (1 / 2 : ℝ) • ((X : 𝔸) + R.dagger X)
      rw [R.dagger.apply_smul, R.dagger.apply_add, R.dagger.apply_apply, add_comm]
    · rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ X, smul_smul]
      norm_num

/-- **The complexified Lie algebra** `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` (Wallach 1988, 2.1.4), with Mathlib's
complex Lie algebra structure `LieAlgebra.ExtendScalars`. -/
abbrev complexLieAlgebra : Type u := ℂ ⊗[ℝ] R.lieAlgebra

/-- **The complex Lie algebra `𝔨`** of the complexified pair: the complex span `ℂ ⊗_ℝ 𝔨₀` of
`realKAlgebra` in `complexLieAlgebra` (`Submodule.baseChange`), closed under the bracket since
`⁅a ⊗ X, b ⊗ Y⁆ = a b ⊗ ⁅X, Y⁆`. -/
def kAlgebra : LieSubalgebra ℂ R.complexLieAlgebra :=
  { toSubmodule := R.realKAlgebra.toSubmodule.baseChange ℂ
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      induction a using TensorProduct.inductionOn with
      | tmul c k =>
        induction b using TensorProduct.inductionOn with
        | tmul d k' =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LieAlgebra.ExtendScalars.bracket_tmul]
          exact Submodule.tmul_mem_baseChange_of_mem _ (R.realKAlgebra.lie_mem k.2 k'.2)
        | add b₁ b₂ h₁ h₂ => rw [map_add, lie_add]; exact Submodule.add_mem _ h₁ h₂
      | add a₁ a₂ h₁ h₂ => rw [map_add, add_lie]; exact Submodule.add_mem _ h₁ h₂ }

/-- The underlying subspace of `kAlgebra` is the base change of `realKAlgebra`. -/
theorem kAlgebra_toSubmodule :
    R.kAlgebra.toSubmodule = R.realKAlgebra.toSubmodule.baseChange ℂ :=
  rfl

/-- `kAlgebra` is the complex span of `1 ⊗ X`, `X ∈ realKAlgebra`. -/
theorem kAlgebra_toSubmodule_eq_span :
    R.kAlgebra.toSubmodule = Submodule.span ℂ
      ((TensorProduct.mk ℝ ℂ R.lieAlgebra 1) '' (R.realKAlgebra : Set R.lieAlgebra)) := by
  rw [kAlgebra_toSubmodule, Submodule.baseChange_eq_span, Submodule.map_coe]
  rfl

/-- **The centre `Z(𝔤_ℂ)` of the universal enveloping algebra** of `complexLieAlgebra`. -/
def envelopingCenter : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :=
  Subalgebra.center ℂ _

end RealReductiveGroup

end Cartan

end Langlands.RealReductive
