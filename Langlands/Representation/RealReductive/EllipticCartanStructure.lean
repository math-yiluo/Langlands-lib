import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion

/-!
# Cartan subalgebras, `⁰𝔤` and the split component

Structure of a Cartan subalgebra `𝔥` of `𝔤` relative to `𝔤 = ⁰𝔤 ⊕ 𝔞_G`, for `R` of inner type.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- In a connected group the identity component is everything. -/
theorem connectedComponentOfOne_eq_top {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [ConnectedSpace Γ] : Subgroup.connectedComponentOfOne Γ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  exact isPreconnected_univ.subset_connectedComponent (Set.mem_univ (1 : Γ)) (Set.mem_univ g)

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The split Lie component `𝔞_G` lies in every Cartan subalgebra: it is central, hence
normalizes `𝔥`, which is self-normalizing. -/
theorem lieSplitComponent_le_cartan (hh : R.IsCartanSubalgebra 𝔥) :
    R.lieSplitComponent ≤ 𝔥.toSubmodule := by
  intro A hA
  have hc : A ∈ LieAlgebra.center ℝ R.lieAlgebra := (R.mem_lieSplitComponent.1 hA).2
  change A ∈ 𝔥
  rw [← hh.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  intro Y _
  have : ⁅Y, A⁆ = 0 := hc Y
  rw [← lie_skew, this, neg_zero]
  exact 𝔥.zero_mem

/-- **`𝔥 = (𝔥 ∩ ⁰𝔤) + 𝔞_G`** for a Cartan subalgebra `𝔥`. -/
theorem exists_add_lieSplitComponent (hR : R.IsInnerType) (hh : R.IsCartanSubalgebra 𝔥)
    {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) :
    ∃ Y₀ ∈ 𝔥, Y₀ ∈ R.lieZeroGroup ∧ ∃ A ∈ R.lieSplitComponent, Y = Y₀ + A := by
  have hY' : Y ∈ R.lieZeroGroup ⊔ R.lieSplitComponent := by
    rw [(R.isCompl_lieZeroGroup_lieSplitComponent hR).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨Y₀, hY₀, A, hA, rfl⟩ := Submodule.mem_sup.1 hY'
  refine ⟨Y₀, ?_, hY₀, A, hA, rfl⟩
  have hA𝔥 : A ∈ 𝔥 := lieSplitComponent_le_cartan hh hA
  have := 𝔥.sub_mem hY hA𝔥
  rwa [add_sub_cancel_right] at this

/-- A root vanishes on the split component, which is central. -/
theorem cartanRoot_apply_eq_zero_of_mem_lieSplitComponent {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot 𝔥 α) {A : 𝔥} (hA : (A : R.lieAlgebra) ∈ R.lieSplitComponent) :
    α A = 0 := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hc : (A : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra :=
    (R.mem_lieSplitComponent.1 hA).2
  have hzero : ∀ v : R.complexLieAlgebra, ⁅(1 : ℂ) ⊗ₜ[ℝ] (A : R.lieAlgebra), v⁆ = 0 := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a X =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      have : ⁅(A : R.lieAlgebra), X⁆ = 0 := by
        rw [← lie_skew, hc X, neg_zero]
      rw [this, TensorProduct.tmul_zero]
    | add v w hv hw =>
      exact (lie_add ((1 : ℂ) ⊗ₜ[ℝ] (A : R.lieAlgebra)) v w).trans (by rw [hv, hw, add_zero])
  have h := (R.mem_cartanRootSpace 𝔥).1 hu A
  rw [hzero] at h
  exact (smul_eq_zero.1 h.symm).resolve_right hu0

/-! ### The exponential on `𝔥 ∩ ⁰𝔤` -/

theorem rangeHomeomorph_symm_spec {M : Type*} [Group M] [TopologicalSpace M]
    {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹]
    {f : M →* 𝔹ˣ} (hf : Topology.IsClosedEmbedding f) (y : f.range) :
    f ((LinearLieGroup.rangeHomeomorph hf).symm y) = y :=
  congrArg Subtype.val ((LinearLieGroup.rangeHomeomorph hf).apply_symm_apply y)

/-- An element of `𝔥 ∩ ⁰𝔤` as an element of `𝔥` has the same image in `𝔸`. -/
@[simp] theorem coe_cartanZeroToCartan (Y : R.cartanZeroLieAlgebra 𝔥) :
    (((R.cartanZeroToCartan 𝔥 Y : 𝔥) : R.lieAlgebra) : 𝔸) = (Y : 𝔸) := by
  exact LinearEquiv.ofInjective_symm_apply (R.cartanInclusion 𝔥)
    (h := R.cartanInclusion_injective 𝔥) ⟨(Y : 𝔸), (Submodule.mem_inf.1 Y.2).1⟩

/-- `exp` of `𝔥 ∩ ⁰𝔤` is the exponential of `G`. -/
theorem coe_cartanZeroExp (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanZeroExp 𝔥 Y : R.zeroGroup) : G) =
      R.exp (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  apply R.toUnits_injective
  apply Units.ext
  rw [coe_toUnits_exp, coe_cartanZeroToCartan]
  unfold cartanZeroExp zeroGroupExp
  exact congrArg Units.val
    (rangeHomeomorph_symm_spec (f := R.toUnits.comp R.zeroGroup.subtype) _ _)

/-- An element of `𝔥 ∩ ⁰𝔤` lies in `⁰𝔤 = R.lieZeroGroup`. -/
theorem cartanZeroToCartan_mem_lieZeroGroup (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanZeroToCartan 𝔥 Y : 𝔥) : R.lieAlgebra) ∈ R.lieZeroGroup := by
  have h := R.zeroLieAlgebraInclusion_mem_lieZeroGroup ⟨(Y : 𝔸), (Submodule.mem_inf.1 Y.2).2⟩
  convert h using 1
  exact Subtype.ext (coe_cartanZeroToCartan Y)

/-- An element of `𝔥` lying in `⁰𝔤` gives an element of `𝔥 ∩ ⁰𝔤`. -/
theorem exists_cartanZeroToCartan_eq {Y : 𝔥} (hY : (Y : R.lieAlgebra) ∈ R.lieZeroGroup) :
    ∃ Y' : R.cartanZeroLieAlgebra 𝔥, R.cartanZeroToCartan 𝔥 Y' = Y := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hmem : (((Y : R.lieAlgebra) : 𝔸)) ∈ R.zeroGroupLieAlgebra := by
    intro t
    refine ⟨⟨R.exp (t • (Y : R.lieAlgebra)), hY t⟩, ?_⟩
    have h := R.toUnits_exp (t • (Y : R.lieAlgebra))
    exact h
  refine ⟨⟨((Y : R.lieAlgebra) : 𝔸), Submodule.mem_inf.2 ⟨⟨Y, rfl⟩, hmem⟩⟩, ?_⟩
  apply R.cartanInclusion_injective 𝔥
  exact coe_cartanZeroToCartan _

/-! ### `𝔥 ∩ ⁰𝔤` and a Cartan subalgebra of `⁰𝔤` -/

section Zero

variable (hR : R.IsInnerType)

/-- `Ad(g)` on `⁰𝔤` for the real reductive structure on `⁰G` is `Ad(g)` of `G`. -/
theorem coe_adjoint_zeroReductive (g : R.zeroGroup) (X : (R.zeroReductive hR).lieAlgebra) :
    (((R.zeroReductive hR).adjoint g X : (R.zeroReductive hR).lieAlgebra) : 𝔸) =
      ((R.adjoint (g : G) (R.zeroLieInclusion hR X) : R.lieAlgebra) : 𝔸) := by
  rw [coe_adjoint_apply, coe_adjoint_apply, zeroReductive_toUnits_apply]
  rfl

/-- **`𝔥 ∩ ⁰𝔤 ⊆ 𝔱`**: if a Cartan subalgebra `𝔱` of `⁰𝔤` lies in the Cartan subalgebra `𝔥` of
`𝔤`, every element of `𝔥 ∩ ⁰𝔤` commutes with `𝔱`, hence normalizes it, hence lies in it. -/
theorem exists_mem_cartan_zero_eq {𝔱 : LieSubalgebra ℝ (R.zeroReductive hR).lieAlgebra}
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    (h𝔱𝔥 : ∀ X : 𝔱, ∃ Y : 𝔥,
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸))
    {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) (hY₀ : Y ∈ R.lieZeroGroup) :
    ∃ X : 𝔱, ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = (Y : 𝔸) := by
  let Z : (R.zeroReductive hR).lieAlgebra :=
    ⟨(Y : 𝔸), (R.mem_lieAlgebra_zeroReductive hR).2 ⟨Y.2, hY₀⟩⟩
  have hZ : Z ∈ 𝔱 := by
    rw [← h𝔱.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro X hX
    obtain ⟨Y', hY'⟩ := h𝔱𝔥 ⟨X, hX⟩
    have hc := R.commute_of_mem_cartan hh hY Y'.2
    have h0 : ⁅Z, X⁆ = 0 := by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
      change (Y : 𝔸) * (X : 𝔸) - (X : 𝔸) * (Y : 𝔸) = 0
      rw [hY', sub_eq_zero]
      exact hc.eq
    rw [h0]
    exact 𝔱.zero_mem
  exact ⟨⟨Z, hZ⟩, rfl⟩

variable [ConnectedSpace R.zeroGroup]

/-- **`B = B₀`**: for connected `⁰G`, the Cartan subgroup of `𝔥` in `⁰G` is
`R₀.compactCartanSubgroup 𝔱`, the centralizer of `𝔱` in the identity component of `⁰G`, for a
Cartan subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` for the real reductive structure `R₀` on `⁰G`. -/
theorem mem_cartanSubgroup_iff_mem_compactCartanSubgroup
    {𝔱 : LieSubalgebra ℝ (R.zeroReductive hR).lieAlgebra}
    (h𝔱 : (R.zeroReductive hR).IsCartanSubalgebra 𝔱) (hh : R.IsCartanSubalgebra 𝔥)
    (h𝔱𝔥 : ∀ X : 𝔱, ∃ Y : 𝔥,
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸))
    (g : R.zeroGroup) :
    g ∈ R.cartanSubgroup 𝔥 ↔ g ∈ (R.zeroReductive hR).compactCartanSubgroup 𝔱 := by
  constructor
  · intro hg
    refine ⟨by rw [connectedComponentOfOne_eq_top]; trivial, fun X hX => ?_⟩
    obtain ⟨Y, hY⟩ := h𝔱𝔥 ⟨X, hX⟩
    apply Subtype.ext
    rw [coe_adjoint_zeroReductive]
    have hXY : R.zeroLieInclusion hR X = (Y : R.lieAlgebra) := Subtype.ext hY
    rw [hXY, hg _ Y.2]
    exact hY.symm
  · rintro ⟨-, hg⟩ Y hY
    obtain ⟨Y₀, hY₀𝔥, hY₀, A, hA, rfl⟩ := exists_add_lieSplitComponent hR hh hY
    rw [map_add, R.adjoint_eq_self_of_mem_lieSplitComponent hR _ hA]
    congr 1
    obtain ⟨X, hX⟩ := exists_mem_cartan_zero_eq hR h𝔱 hh
      (fun X => h𝔱𝔥 X) hY₀𝔥 hY₀
    have hXY : R.zeroLieInclusion hR (X : (R.zeroReductive hR).lieAlgebra) = Y₀ := Subtype.ext hX
    apply Subtype.ext
    rw [← hXY, ← coe_adjoint_zeroReductive, hg _ X.2]
    rfl

end Zero

/-! ### The centralizer of a Cartan subgroup -/

/-- `exp(t Y)` lies in the Cartan subgroup for `Y ∈ 𝔥 ∩ ⁰𝔤`. -/
theorem exp_smul_mem_cartanSubgroup (hh : R.IsCartanSubalgebra 𝔥) {Y : R.lieAlgebra}
    (hY : Y ∈ 𝔥) (hY₀ : Y ∈ R.lieZeroGroup) (t : ℝ) :
    (⟨R.exp (t • Y), hY₀ t⟩ : R.zeroGroup) ∈ R.cartanSubgroup 𝔥 := by
  intro Z hZ
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [R.coe_toUnits_exp, SetLike.val_smul]
  exact ((R.commute_of_mem_cartan hh hY hZ).smul_left t).exp_left

/-- **Every element of `⁰G` commuting with `B` belongs to `B`**: an element commuting with every
element of the Cartan subgroup of a Cartan subalgebra `𝔥` centralizes `𝔥 ∩ ⁰𝔤` (differentiate
`g exp(tY) g⁻¹ = exp(tY)` at `t = 0`) and the central `𝔞_G`, hence `𝔥`. -/
theorem mem_cartanSubgroup_of_commute (hR : R.IsInnerType) (hh : R.IsCartanSubalgebra 𝔥)
    {g : R.zeroGroup} (hg : ∀ b ∈ R.cartanSubgroup 𝔥, Commute g b) :
    g ∈ R.cartanSubgroup 𝔥 := by
  intro Y hY
  obtain ⟨Y₀, hY₀𝔥, hY₀, A, hA, rfl⟩ := exists_add_lieSplitComponent hR hh hY
  rw [map_add, R.adjoint_eq_self_of_mem_lieSplitComponent hR _ hA]
  congr 1
  have hexp : ∀ t : ℝ, R.exp (t • R.adjoint (g : G) Y₀) = R.exp (t • Y₀) := by
    intro t
    rw [← LinearEquiv.map_smul, exp_adjoint_eq]
    have hc := congrArg Subtype.val (hg _ (exp_smul_mem_cartanSubgroup hh hY₀𝔥 hY₀ t)).eq
    simp only [Subgroup.coe_mul] at hc
    rw [hc, mul_inv_cancel_right]
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have h1 := R.hasDerivAt_toUnits_exp_smul (R.adjoint (g : G) Y₀)
  have h2 := R.hasDerivAt_toUnits_exp_smul Y₀
  simp only [hexp] at h1
  exact Subtype.ext (h1.unique h2)

end Langlands.RealReductive.RealReductiveGroup
