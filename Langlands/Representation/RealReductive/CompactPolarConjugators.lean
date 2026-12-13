import Langlands.Representation.RealReductive.PolarConjugationGrowth
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Local support of conjugation near a compact element -/

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "V" => (R.pSpace ⊓ R.lieZeroGroup : Submodule ℝ R.lieAlgebra)
local notation "Q" => involutionTraceForm R.dagger

private theorem continuous_polarTrace : Continuous (fun p : A × A => Q p.1 p.2) := by
  have hσ := R.dagger.linear.continuous_of_finiteDimensional
  have ht := (regularTrace A).continuous_of_finiteDimensional
  exact (ht.comp ((hσ.comp continuous_fst).mul continuous_snd)).add
    (ht.comp ((hσ.comp continuous_snd).mul continuous_fst))

private def raySpeed (b : G) (X : V) : ℝ :=
  polarConjugateSpeed R.dagger ((X : R.lieAlgebra) : A) (R.toUnits b) 1

private theorem continuous_raySpeed : Continuous (fun p : G × V => R.raySpeed p.1 p.2) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hx : Continuous (fun p : G × V => ((p.2 : R.lieAlgebra) : A)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hb : Continuous (fun p : G × V => (R.toUnits p.1 : A)) :=
    Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_fst)
  have hc : Continuous (fun p : G × V => polarConjugate ((p.2 : R.lieAlgebra) : A)
      (R.toUnits p.1) 1) := by
    simp only [polarConjugate, one_smul]
    exact ((NormedSpace.exp_continuous.comp hx).mul hb).mul (NormedSpace.exp_continuous.comp hx.neg)
  exact continuous_const.mul (R.continuous_polarTrace.comp
    (((hx.mul hc).sub (hc.mul hx)).prodMk hc))

private theorem uniform_pos_on_compact {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    {s : Set E} (hs : IsCompact s) (f : Y → E → ℝ) (hf : Continuous (fun p : Y × E => f p.1 p.2))
    {b : Y} (hb : ∀ X ∈ s, 0 < f b X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 b, ∀ X ∈ s, δ ≤ f y X := by
  have hc : Continuous (f b) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨d, hd, he⟩ := hs.exists_forall_le' hc.continuousOn hb
  refine ⟨d / 2, half_pos hd, hs.eventually_forall_of_forall_eventually ?_⟩
  intro X hX
  exact (hf.continuousAt.eventually
    (lt_mem_nhds ((half_lt_self hd).trans_le (he X hX)))).mono (fun _ h => le_of_lt h)

set_option maxHeartbeats 850000 in
private theorem uniform_raySpeed {b : G} (hb : b ∈ R.maximalCompact)
    (hfix : ∀ X : R.lieAlgebra, X ∈ R.pSpace → X ∈ R.lieZeroGroup →
      R.adjoint b X = X → X = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 b, ∀ X ∈ Metric.sphere (0 : V) 1, δ ≤ R.raySpeed y X := by
  let := FiniteDimensional.proper ℝ V
  have hunit := (R.mem_maximalCompact_iff_dagger_mul_self b).mp hb
  have hunit' : (R.toUnits b : A) * R.dagger (R.toUnits b : A) = 1 := by
    have he : R.dagger (R.toUnits b : A) = (↑(R.toUnits b)⁻¹ : A) := by
      simpa only [mul_assoc, Units.mul_inv, mul_one, one_mul] using
        congrArg (fun z : A => z * (↑(R.toUnits b)⁻¹ : A)) hunit
    rw [he, Units.mul_inv]
  have hs := isCompact_sphere (0 : V) 1
  refine uniform_pos_on_compact hs R.raySpeed R.continuous_raySpeed ?_
  intro X hX
  apply polarConjugateSpeed_pos R.dagger R.dagger_isPositive (R.mem_pSpace.mp X.2.1) hunit hunit'
  intro h
  have hz : X = 0 := Subtype.ext (hfix _ X.2.1 X.2.2 ((R.adjoint_eq_self_iff_commute _ _).mpr h))
  simp [hz] at hX

private theorem polarConjugate_eq (X : V) (y : G) (hX : X ≠ 0) :
    polarConjugate (((‖X‖⁻¹ • X : V) : R.lieAlgebra) : A) (R.toUnits y) ‖X‖ =
      (R.toUnits (R.exp X * y * (R.exp X)⁻¹) : A) := by
  rw [← R.exp_neg, map_mul, map_mul, Units.val_mul, Units.val_mul, R.coe_toUnits_exp,
    R.coe_toUnits_exp]
  simp only [polarConjugate, SetLike.val_smul, smul_neg, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX), one_smul, NegMemClass.coe_neg]

private theorem bounded_polar_conjugators {b : G} (hb : b ∈ R.maximalCompact)
    (hfix : ∀ X : R.lieAlgebra, X ∈ R.pSpace → X ∈ R.lieZeroGroup →
      R.adjoint b X = X → X = 0) {S : Set G} (hS : IsCompact S) :
    ∃ r : ℝ, ∀ᶠ y in 𝓝 b, ∀ X : V, R.exp X * y * (R.exp X)⁻¹ ∈ S → ‖X‖ ≤ r := by
  obtain ⟨δ, hδ, he⟩ := R.uniform_raySpeed hb hfix
  have hu : Continuous (fun g : G => (R.toUnits g : A)) := Units.continuous_val.comp R.isEmbedding.continuous
  have hc : Continuous (fun g : G => Q (R.toUnits g) (R.toUnits g)) :=
    R.continuous_polarTrace.comp (hu.prodMk hu)
  obtain ⟨M, hM⟩ := (hS.image hc).bddAbove
  refine ⟨max 1 (M / δ + 1), he.mono fun y hy X hX => ?_⟩
  rcases le_or_gt ‖X‖ 1 with h | h
  · exact h.trans (le_max_left ..)
  have hn : X ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
  let U : V := ‖X‖⁻¹ • X
  have hU : U ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hn
  have ht := polarConjugateSpeed_le R.dagger R.dagger_isPositive
    (R.mem_pSpace.mp U.2.1) (R.toUnits y) h
  rw [show U = _ from rfl, R.polarConjugate_eq X y hn] at ht
  have hl : δ * (‖X‖ - 1) ≤ M := (mul_le_mul_of_nonneg_right (hy U hU) (sub_nonneg.mpr h.le)).trans
    (ht.trans (hM (mem_image_of_mem _ hX)))
  apply le_max_of_le_right
  rw [← sub_le_iff_le_add, le_div_iff₀ hδ, mul_comm]
  exact hl

/-- If a compact element fixes no nonzero polar vector of the norm-one group,
conjugators taking nearby elements into a given compact set are uniformly confined
to a compact subset of that group. -/
theorem exists_isCompact_conjugators {b : G} (hb : b ∈ R.maximalCompact)
    (hfix : ∀ X : R.lieAlgebra, X ∈ R.pSpace → X ∈ R.lieZeroGroup →
      R.adjoint b X = X → X = 0) {S : Set G} (hS : IsCompact S) :
    ∃ T : Set R.zeroGroup, IsCompact T ∧ ∀ᶠ y in 𝓝 b, ∀ x : R.zeroGroup,
      (x : G)⁻¹ * y * (x : G) ∈ S → x ∈ T := by
  let := FiniteDimensional.proper ℝ V
  have hK := R.isCompact_maximalCompact
  obtain ⟨r, hr⟩ := R.bounded_polar_conjugators hb hfix ((hK.inv.mul hS).mul hK)
  have hc : Continuous (fun X : V => R.exp X) := R.continuous_exp.comp continuous_subtype_val
  refine ⟨_, R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hK.mul ((isCompact_closedBall (0 : V) r).image hc)).inv, hr.mono fun y hy x hx => ?_⟩
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k, Z⟩, heq⟩ := e.surjective (x : G)⁻¹
  rw [he, R.cartanMap_apply] at heq
  have hz : (Z : R.lieAlgebra) ∈ R.lieZeroGroup := by
    rw [R.mem_lieZeroGroup_iff_exp, show R.exp Z = (k : G)⁻¹ * (x : G)⁻¹ by
      rw [← heq, inv_mul_cancel_left]]
    exact R.zeroGroup.mul_mem (R.zeroGroup.inv_mem (R.maximalCompact_le_zeroGroup k.2))
      (R.zeroGroup.inv_mem x.2)
  let X : V := ⟨Z, Z.2, hz⟩
  have hX : ‖X‖ ≤ r := by
    apply hy X
    refine ⟨(k : G)⁻¹ * ((x : G)⁻¹ * y * (x : G)),
      Set.mul_mem_mul (Set.inv_mem_inv.mpr k.2) hx, k, k.2, ?_⟩
    change _ = R.exp Z * y * (R.exp Z)⁻¹
    rw [show (x : G) = ((k : G) * R.exp Z)⁻¹ by rw [heq, inv_inv]]
    group
  change (x : G)⁻¹ ∈ (R.maximalCompact : Set G) * ((fun X : V => R.exp X) '' Metric.closedBall (0 : V) r)
  exact ⟨k, k.2, R.exp Z, ⟨X, by simpa [Metric.mem_closedBall] using hX, rfl⟩, heq⟩

end Langlands.RealReductive.RealReductiveGroup
