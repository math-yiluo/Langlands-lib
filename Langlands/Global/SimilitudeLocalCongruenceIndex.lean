import Langlands.Global.SimilitudeCongruenceLocal
import Langlands.Shimura.Unitary.SimilitudeLocalOrderVolume
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Relative indices of local similitude congruence groups -/

noncomputable section

open Function MeasureTheory Metric Module Set
open scoped ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

section HaarIndex

variable {G : Type*} [Group G]

@[to_additive addRelIndex_mul_measure_of_le]
theorem relIndex_mul_measure_of_le [MeasurableSpace G] [MeasurableMul G]
    (J K : Subgroup G) (hJK : J ≤ K) (hJ : MeasurableSet (J : Set G))
    (hK : MeasurableSet (K : Set G)) [J.IsFiniteRelIndex K]
    (μ : Measure G) [μ.IsMulLeftInvariant] :
    (J.relIndex K : ℝ≥0∞) * μ J = μ K := by
  have hj : MeasurableEmbedding (K.subtype : K → G) := MeasurableEmbedding.subtype_coe hK
  let : MeasurableMul K :=
    ⟨fun c => ((measurable_const_mul (c : G)).comp hj.measurable).subtype_mk,
      fun c => ((measurable_mul_const (c : G)).comp hj.measurable).subtype_mk⟩
  let μK := μ.comap K.subtype
  let : μK.IsMulLeftInvariant := Measure.IsMulLeftInvariant.comap μ hj
  let : (J.subgroupOf K).FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
    inferInstance
  have himg : (K.subtype : K → G) '' (J.subgroupOf K : Set K) = (J : Set G) := by
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun hx => ⟨⟨x, hJK hx⟩, hx, rfl⟩⟩
  have hu : (K.subtype : K → G) '' (univ : Set K) = (K : Set G) := by
    rw [Set.image_univ]
    exact Subtype.range_val
  have h := (J.subgroupOf K).index_mul_measure (hJ.preimage hj.measurable) μK
  simpa only [μK, hj.comap_apply, himg, hu, Subgroup.relIndex] using h

@[to_additive addIsFiniteRelIndex_of_isOpen_isCompact]
theorem isFiniteRelIndex_of_isOpen_isCompact [TopologicalSpace G] [IsTopologicalGroup G]
    (J K : Subgroup G) (hJ : IsOpen (J : Set G)) (hK : IsCompact (K : Set G)) :
    J.IsFiniteRelIndex K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Finite (K ⧸ J.subgroupOf K) :=
    (J.subgroupOf K).quotient_finite_of_isOpen (Subgroup.subgroupOf_isOpen K J hJ)
  exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr Subgroup.finiteIndex_of_finite_quotient

end HaarIndex

section Local

section Subgroups

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] (σ : AlgebraInvolution F A)

/-- The additive group of Lie vectors belonging to a scalar multiple of an order. -/
def orderLieAddSubgroup (Λ : Subring A) (a : F) : AddSubgroup σ.similitudeLieAlgebra :=
  (a • Λ.toAddSubgroup).comap σ.similitudeLieAlgebra.subtype.toAddMonoidHom

theorem orderLieAddSubgroup_mono {Λ₁ Λ₂ : Subring A} (h : Λ₁ ≤ Λ₂) (a : F) :
    σ.orderLieAddSubgroup Λ₁ a ≤ σ.orderLieAddSubgroup Λ₂ a := by
  intro x hx
  change (x : A) ∈ a • (Λ₂ : Set A)
  exact Set.smul_set_mono h hx

theorem orderCongruenceSubgroup_mono {Λ₁ Λ₂ : Subring A} (h : Λ₁ ≤ Λ₂) (N : ℕ) :
    σ.orderCongruenceSubgroup Λ₁ N ≤ σ.orderCongruenceSubgroup Λ₂ N :=
  fun _ hg => ⟨Set.smul_set_mono h hg.1, Set.smul_set_mono h hg.2⟩

end Subgroups

variable {F A : Type*} [NontriviallyNormedField F] [Ring A] [Algebra F A]
  [IsUltrametricDist F] [ProperSpace F] [TopologicalSpace A] [IsModuleTopology F A]
  (σ : AlgebraInvolution F A)

private theorem isCompact_isOpen_order_smul {ι : Type*} [Fintype ι] (Λ : Subring A)
    (b : Basis ι F A) (hb : ∀ x : A, x ∈ Λ ↔ ∀ i, ‖b.repr x i‖ ≤ 1) {a : F} (ha : a ≠ 0) :
    IsCompact (a • (Λ : Set A)) ∧ IsOpen (a • (Λ : Set A)) := by
  let : ContinuousAdd A := IsModuleTopology.toContinuousAdd F A
  let e : A ≃ₜ (ι → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have he : (Λ : Set A) = e ⁻¹' Set.pi univ (fun _ => closedBall (0 : F) 1) := by
    ext x
    change x ∈ Λ ↔ b.equivFun x ∈ Set.pi univ (fun _ => closedBall (0 : F) 1)
    simpa only [Basis.equivFun_apply, Set.mem_pi, Set.mem_univ, true_implies,
      mem_closedBall, dist_zero_right] using hb x
  have hc : IsCompact (Λ : Set A) := by
    rw [he, e.isCompact_preimage]
    exact isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have ho : IsOpen (Λ : Set A) := by
    rw [he]
    exact (isOpen_set_pi finite_univ
      (fun _ _ => IsUltrametricDist.isOpen_closedBall _ one_ne_zero)).preimage e.continuous
  exact ⟨hc.image (continuous_const_smul a),
    by rw [← preimage_smul_inv₀ ha]; exact ho.preimage (continuous_const_smul _)⟩

variable [CompleteSpace F] [T2Space A]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem isCompact_isOpen_orderLieAddSubgroup {ι : Type*} [Fintype ι] (Λ : Subring A)
    (b : Basis ι F A) (hb : ∀ x : A, x ∈ Λ ↔ ∀ i, ‖b.repr x i‖ ≤ 1) {a : F} (ha : a ≠ 0) :
    IsCompact (σ.orderLieAddSubgroup Λ a : Set σ.similitudeLieAlgebra) ∧
      IsOpen (σ.orderLieAddSubgroup Λ a : Set σ.similitudeLieAlgebra) := by
  let : FiniteDimensional F A := Module.Finite.of_basis b
  let : IsTopologicalAddGroup A := IsModuleTopology.isTopologicalAddGroup F A
  have hclosed : IsClosed (σ.similitudeLieAlgebra : Set A) :=
    σ.similitudeLieAlgebra.toSubmodule.closed_of_finiteDimensional
  obtain ⟨hc, ho⟩ := isCompact_isOpen_order_smul Λ b hb ha
  exact ⟨hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hc,
    ho.preimage continuous_subtype_val⟩

variable [IsTopologicalRing A]

omit [CompleteSpace F] [T2Space A] in
private theorem isOpen_orderCongruenceSubgroup {ι : Type*} [Fintype ι] (Λ : Subring A)
    (b : Basis ι F A) (hb : ∀ x : A, x ∈ Λ ↔ ∀ i, ‖b.repr x i‖ ≤ 1) {N : ℕ}
    (hN : (N : F) ≠ 0) : IsOpen (σ.orderCongruenceSubgroup Λ N : Set σ.similitudes) := by
  have hu : Continuous (σ.underlyingUnit : σ.similitudes → Aˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hf : Continuous (fun g : σ.similitudes => (σ.underlyingUnit g : A) - 1) :=
    (Units.continuous_val.comp hu).sub continuous_const
  have ho := (isCompact_isOpen_order_smul Λ b hb hN).2
  exact (ho.preimage hf).inter (ho.preimage (hf.comp continuous_inv))

variable [CharZero F] [Nontrivial A] [Module.Finite F A]
    [MeasurableSpace σ.similitudeLieAlgebra] [BorelSpace σ.similitudeLieAlgebra]
    [MeasurableSpace σ.similitudes] [BorelSpace σ.similitudes]
    [MeasurableAdd σ.similitudeLieAlgebra] [MeasurableMul σ.similitudes]

/-- At sufficiently deep levels the group relative index of two nested orders equals
the relative index of their Lie lattices. -/
theorem exists_orderCongruence_relIndex_eq (μ : Measure σ.similitudeLieAlgebra) [μ.IsAddHaarMeasure]
    (μG : Measure σ.similitudes) [μG.IsHaarMeasure] (Λ₁ Λ₂ : Subring A) (hΛ : Λ₁ ≤ Λ₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Basis ι F A)
    (hb₁ : ∀ x : A, x ∈ Λ₁ ↔ ∀ i, ‖b₁.repr x i‖ ≤ 1)
    (hb₂ : ∀ x : A, x ∈ Λ₂ ↔ ∀ i, ‖b₂.repr x i‖ ≤ 1) :
    ∃ δ > (0 : ℝ), ∀ N : ℕ, N ≠ 0 → ‖(N : F)‖ < δ →
      (σ.orderCongruenceSubgroup Λ₁ N).IsFiniteRelIndex (σ.orderCongruenceSubgroup Λ₂ N) ∧
      (σ.orderCongruenceSubgroup Λ₁ N).relIndex (σ.orderCongruenceSubgroup Λ₂ N) =
        (σ.orderLieAddSubgroup Λ₁ (N : F)).relIndex (σ.orderLieAddSubgroup Λ₂ (N : F)) := by
  classical
  obtain ⟨c, hc, h⟩ := σ.exists_localOrderExponentialVolume (I := ι) μ μG
  obtain ⟨δ₁, hδ₁, h₁⟩ := h Λ₁ b₁ hb₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := h Λ₂ b₂ hb₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun N hN hδ => ?_⟩
  let J := σ.orderCongruenceSubgroup Λ₁ N
  let K := σ.orderCongruenceSubgroup Λ₂ N
  let L := σ.orderLieAddSubgroup Λ₁ (N : F)
  let M := σ.orderLieAddSubgroup Λ₂ (N : F)
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨_, _, hμ₁⟩ := h₁ _ hNF (hδ.trans_le (min_le_left _ _))
  obtain ⟨e₂, _, hμ₂⟩ := h₂ _ hNF (hδ.trans_le (min_le_right _ _))
  change μG J = (c : ℝ≥0∞) * μ L at hμ₁
  change μG K = (c : ℝ≥0∞) * μ M at hμ₂
  obtain ⟨hLc, hLo⟩ := σ.isCompact_isOpen_orderLieAddSubgroup Λ₁ b₁ hb₁ hNF
  obtain ⟨hMc, _⟩ := σ.isCompact_isOpen_orderLieAddSubgroup Λ₂ b₂ hb₂ hNF
  have hJo : IsOpen (J : Set σ.similitudes) := σ.isOpen_orderCongruenceSubgroup Λ₁ b₁ hb₁ hNF
  have hKc : IsCompact (K : Set σ.similitudes) := by
    let : CompactSpace (σ.localOrderLieLattice Λ₂ (N : F)) := isCompact_iff_compactSpace.mp hMc
    let : CompactSpace K := e₂.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  let hJ : J.IsFiniteRelIndex K := isFiniteRelIndex_of_isOpen_isCompact J K hJo hKc
  let : IsTopologicalAddGroup σ.similitudeLieAlgebra :=
    isTopologicalAddGroup_induced σ.similitudeLieAlgebra.subtype
  let : L.IsFiniteRelIndex M := addIsFiniteRelIndex_of_isOpen_isCompact L M hLo hMc
  refine ⟨hJ, ?_⟩
  have hg := relIndex_mul_measure_of_le J K (σ.orderCongruenceSubgroup_mono hΛ N)
    hJo.measurableSet hKc.isClosed.measurableSet μG
  have ha := addRelIndex_mul_measure_of_le L M (σ.orderLieAddSubgroup_mono hΛ (N : F))
    hLo.measurableSet hMc.isClosed.measurableSet μ
  rw [hμ₁, hμ₂, ← ha] at hg
  have he : (c : ℝ≥0∞) * (μ L * ↑(J.relIndex K)) =
      (c : ℝ≥0∞) * (μ L * ↑(L.relIndex M)) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hg
  have hvol : μ L ≠ 0 := hLo.measure_ne_zero μ ⟨0, L.zero_mem⟩
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  exact_mod_cast (ENNReal.mul_right_inj hvol hLc.measure_lt_top.ne).mp
    ((ENNReal.mul_right_inj hc' ENNReal.coe_ne_top).mp he)

end Local

end Langlands.Shimura.AlgebraInvolution
