import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CartanZeroReductive
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # The elliptic Cartan normalizer meets each component of the zero group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local instance connectedComponentNormal {D : Type*} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] : (Subgroup.connectedComponentOfOne D).Normal where
  conj_mem x hx a := by
    have hc : Continuous fun y : D => a * y * a⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    have h := hc.image_connectedComponent_subset (1 : D)
    rw [mul_one, mul_inv_cancel] at h
    exact h ⟨x, hx, rfl⟩

variable (R 𝔥) in
/-- The projection from the Cartan normalizer to the component group of `⁰G`. -/
def cartanNormalizerComponentMap :
    Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) →*
      R.zeroGroup ⧸ Subgroup.connectedComponentOfOne R.zeroGroup :=
  (QuotientGroup.mk' _).comp (Subgroup.normalizer _).subtype

private theorem conjSubalgebra_eq_of_adjoint_mem
    (hh : R.IsCartanSubalgebra 𝔥) {X : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements 𝔥)
    {g : G} (hg : R.adjoint g X ∈ 𝔥) : R.conjSubalgebra g 𝔥 = 𝔥 := by
  let e := R.adjointLie g
  have hle : 𝔥 ≤ R.conjSubalgebra g 𝔥 := by
    intro Y hY
    refine ⟨e.symm Y, ?_, e.apply_symm_apply Y⟩
    change e.symm Y ∈ 𝔥.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements hh hX]
    apply LinearMap.mem_ker.mpr
    apply e.injective
    change e ⁅X, e.symm Y⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, map_zero]
    apply Subtype.ext
    exact sub_eq_zero.mpr (R.commute_of_mem_cartan hh hg hY).eq
  apply Eq.symm
  apply LieSubalgebra.toSubmodule_injective
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  exact ((R.finrank_cartan_eq_rank (R.isCartanSubalgebra_conjSubalgebra g hh)).trans
    (R.finrank_cartan_eq_rank hh).symm).le

/-- Every connected component of `⁰G` meets the normalizer of the Cartan subgroup
of an elliptic Cartan subalgebra. -/
theorem surjective_cartanNormalizerComponentMap (hI : R.IsInnerType) (hh : R.IsEllipticCartan 𝔥) :
    Function.Surjective (R.cartanNormalizerComponentMap 𝔥) := by
  let S := R.zeroReductive hI
  let H := Subgroup.connectedComponentOfOne R.zeroGroup
  let Q := R.zeroGroup ⧸ H
  let : DiscreteTopology Q := QuotientGroup.discreteTopology S.isOpen_connectedComponentOfOne
  let c : R.maximalCompact →* R.zeroGroup :=
    (Subgroup.subtype _).comp R.maximalCompactZeroGroupEquiv.toMonoidHom
  have hc : Continuous c := continuous_subtype_val.comp R.maximalCompactZeroGroupEquiv.continuous
  intro q
  let C := {k : R.maximalCompact | (c k : Q) = q}
  have hCclosed : IsClosed C :=
    isClosed_singleton.preimage (QuotientGroup.continuous_mk.comp hc)
  have hCnonempty : C.Nonempty := by
    obtain ⟨k, hk⟩ := (compactCartanIdentityComponent S).2.1 q
    let k' : R.maximalCompact := ⟨(k : R.zeroGroup), by
      change (k : R.zeroGroup) ∈ R.maximalCompact.subgroupOf R.zeroGroup
      rw [← R.zeroReductive_maximalCompact hI]
      exact k.property⟩
    exact ⟨k', hk⟩
  obtain ⟨X, hX, hX₀⟩ := R.exists_cartanRegularElement_mem_lieZeroGroup hI hh.1.1
  have hXk : X ∈ R.realKAlgebra := by
    obtain ⟨U, rfl⟩ := R.exists_zeroLieInclusion_eq hI hX₀
    exact R.mem_realKAlgebra.mpr
      (S.mem_realKAlgebra.mp ((R.isCompactCartan_zeroCartanSubalgebra hI hh).2 hX.1))
  let L : 𝔸 →L[ℝ] ℝ :=
    ((Langlands.Algebra.regularTrace ℝ 𝔸).comp (LinearMap.mulRight ℝ (X : 𝔸))).toContinuousLinearMap
  have hL (Y : R.lieAlgebra) : L (Y : 𝔸) = R.lieAlgebraTraceForm Y X :=
    (R.lieAlgebraTraceForm_apply Y X).symm
  let F (k : R.maximalCompact) := R.lieAlgebraTraceForm (R.adjoint (k : G) X) X
  have hF : Continuous F := by
    have hU : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
      R.isClosedEmbedding.continuous.comp continuous_subtype_val
    have hAd : Continuous (fun k : R.maximalCompact =>
        ((R.adjoint (k : G) X : R.lieAlgebra) : 𝔸)) := by
      simp only [R.coe_adjoint_apply]
      exact ((Units.continuous_val.comp hU).mul continuous_const).mul
        (Units.continuous_val.comp hU.inv)
    simpa only [F, ← hL, Function.comp_def] using L.continuous.comp hAd
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨k, hk, hmax⟩ := hCclosed.isCompact.exists_isMaxOn hCnonempty hF.continuousOn
  let T := R.adjoint (k : G) X
  have hTk : T ∈ R.realKAlgebra := R.maximalCompactAdjoint_mem_realKAlgebra k hXk
  let Z := ⁅T, X⁆
  have hZk : Z ∈ R.realKAlgebra := R.realKAlgebra.lie_mem hTk hXk
  let j (t : ℝ) : R.maximalCompact :=
    ⟨R.exp (t • Z), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hZk)⟩
  have hj : Continuous j :=
    (R.continuous_exp.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hj₀ : c (j 0) = 1 := by
    apply Subtype.ext
    change R.exp ((0 : ℝ) • Z) = 1
    rw [zero_smul, R.exp_zero]
  have hcomp (t : ℝ) : c (j t) ∈ H := by
    have himage := (hc.comp hj).image_connectedComponent_subset (0 : ℝ)
    rw [Function.comp_apply, hj₀] at himage
    exact himage ⟨t, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, rfl⟩
  let f (t : ℝ) := R.lieAlgebraTraceForm (R.adjoint (R.exp (t • Z)) T) X
  have hfmax (t : ℝ) : f t ≤ f 0 := by
    have hmem : j t * k ∈ C := by
      change (c (j t * k) : Q) = q
      have hq : (c (j t) : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr (hcomp t)
      rw [map_mul, QuotientGroup.mk_mul, hq, one_mul]
      exact hk
    have hbound := hmax hmem
    change F (j t * k) ≤ F k at hbound
    simpa only [F, f, T, j, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply,
      zero_smul, R.exp_zero, map_one, LinearEquiv.coe_one, id_eq] using hbound
  have hfder : HasDerivAt f (R.lieAlgebraTraceForm ⁅Z, T⁆ X) 0 := by
    have hprod := ((R.hasDerivAt_toUnits_exp_smul Z).mul_const (T : 𝔸)).fun_mul
      (R.hasDerivAt_toUnits_exp_smul (-Z))
    have hAd : HasDerivAt (fun t : ℝ => (R.adjoint (R.exp (t • Z)) T : 𝔸))
        (⁅Z, T⁆ : R.lieAlgebra) 0 := by
      simpa only [R.coe_adjoint_apply, ← map_inv, ← R.exp_neg, smul_neg,
        zero_smul, neg_zero, R.exp_zero, map_one, Units.val_one, one_mul, mul_one, NegMemClass.coe_neg,
        mul_neg, ← sub_eq_add_neg, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
        using hprod
    simpa only [f, ← hL, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt 0 hAd
  have hvanish := (show IsLocalMax f 0 from Filter.Eventually.of_forall hfmax).hasDerivAt_eq_zero hfder
  have htrace := R.lieAlgebraTraceForm_lie_left T Z X
  rw [← lie_skew T Z, map_neg, LinearMap.neg_apply, hvanish, neg_zero] at htrace
  have hcomm : Z = 0 := by
    by_contra hn
    have hpos := R.lieAlgebraTraceForm_daggerLie_pos hn
    have hdagger : R.daggerLie Z = -Z := Subtype.ext (R.mem_realKAlgebra.mp hZk)
    rw [hdagger, map_neg, ← htrace] at hpos
    exact lt_irrefl _ hpos
  have hT : T ∈ 𝔥 := by
    change T ∈ 𝔥.toSubmodule
    rw [← R.ker_ad_eq_of_mem_cartanRegularElements hh.1.1 hX]
    apply LinearMap.mem_ker.mpr
    change ⁅X, T⁆ = 0
    rw [← lie_skew X T]
    change -Z = 0
    rw [hcomm, neg_zero]
  have hkn := conjSubalgebra_eq_of_adjoint_mem hh.1.1 hX hT
  have hn : c k ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) :=
    (R.mem_cartanNormalizer_iff hI hh.1.1
      (fun _ hY _ hW => R.commute_of_mem_cartan hh.1.1 hY hW) (c k)).mpr hkn
  exact ⟨⟨c k, hn⟩, hk⟩

end Langlands.RealReductive.RealReductiveGroup
