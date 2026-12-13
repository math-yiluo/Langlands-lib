import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.CartanOrbitalBump
import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.GlobalizationGroupLaw
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint

/-! # Regular conjugation in the maximal compact subgroup -/

open Langlands.LinearLieGroup Langlands.QuotientIntegration
  Langlands.RealReductive.GlobalizationGroupLaw Set Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- In the absence of a split central factor, a compact regular centralizer implies that
the group has a compact Cartan subalgebra. -/
theorem hasCompactCartan_of_isEllipticRegular (hR : R.IsConnectedRealPoints)
    (hTop : R.zeroGroup = ⊤) {γ : G} (hγ : R.IsEllipticRegular γ) : R.HasCompactCartan := by
  let t : R.zeroGroup := ⟨γ, by simp [hTop]⟩
  let h := R.fixedSubalgebra γ
  let H := R.cartanSubgroup h
  obtain ⟨hh, -, -, hHZ, -⟩ :=
    (cartanSubgroupStatement A G R hR).2.2.1.2.2 t hγ.1
  have hHc : IsCompact (H : Set R.zeroGroup) := by
    have hZc := R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage hγ.2
    refine hZc.of_isClosed_subset (R.isClosed_cartanSubgroup h) fun s hs => ?_
    exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp (hHZ hs))), s.property⟩
  obtain ⟨g, hg⟩ := (cartanSubgroupStatement A G R hR).1.1 h hh
  let h' := R.conjSubalgebra (g : G) h
  have hH' : IsCompact (R.cartanSubgroup h' : Set R.zeroGroup) := by
    change IsCompact (R.cartanSubgroup (R.conjSubalgebra (g : G) h) : Set R.zeroGroup)
    rw [R.cartanSubgroup_conjSubalgebra, Subgroup.coe_map]
    exact hHc.image ((continuous_const.mul continuous_id).mul continuous_const)
  let V := R.cartanSplitSubspace h'
  obtain ⟨e, -⟩ := R.exists_cartanSubgroupPolar hg
  let : CompactSpace (R.cartanSubgroup h') := isCompact_iff_compactSpace.mp hH'
  let : CompactSpace (R.cartanCompactPart h' × V) :=
    Function.Surjective.compactSpace e.symm.continuous e.symm.surjective
  let : CompactSpace V := Function.Surjective.compactSpace
    (continuous_snd : Continuous (Prod.snd : R.cartanCompactPart h' × V → V))
    (fun X => ⟨(1, X), rfl⟩)
  have hV (X : R.lieAlgebra) (hX : X ∈ h') (hp : X ∈ R.pSpace) : X = 0 := by
    let Y : V := ⟨X, R.mem_cartanSplitSubspace.mpr ⟨hX, hp, fun _ => by simp [hTop]⟩⟩
    by_contra hne
    let : Nontrivial V := ⟨⟨Y, 0, fun he => hne (congrArg Subtype.val he)⟩⟩
    exact NormedSpace.unbounded_univ ℝ V isCompact_univ.isBounded
  refine ⟨h', hg.1, fun X hX => ?_⟩
  have hDX : R.daggerLie X ∈ h' := by
    have hθ : -(R.daggerLie X) ∈ h' := lieCartan_mem_of_isThetaStableCartan hg hX
    change R.daggerLie X ∈ h'.toSubmodule
    simpa only [neg_neg] using h'.toSubmodule.neg_mem hθ
  have hp : X + R.daggerLie X ∈ R.pSpace := by
    change R.dagger ((X : A) + R.dagger (X : A)) = (X : A) + R.dagger (X : A)
    rw [R.dagger.apply_add, R.dagger.apply_apply, add_comm]
  have hz := congrArg Subtype.val (hV (X + R.daggerLie X) (h'.add_mem hX hDX) hp)
  change (X : A) + R.dagger (X : A) = 0 at hz
  exact R.mem_realKAlgebra.mpr (eq_neg_of_add_eq_zero_right hz)

/-- A regular element of the maximal compact subgroup fixes a compact Cartan subalgebra
when the group has a compact Cartan and its maximal compact subgroup is connected. -/
theorem isCompactCartan_fixedSubalgebra_of_isRegular_maximalCompact
    [ConnectedSpace R.zeroGroup] (hR : R.IsConnectedRealPoints)
    (hc : R.HasCompactCartan) {k : R.maximalCompact}
    (hk : R.IsRegular (k : G)) : R.IsCompactCartan (R.fixedSubalgebra (k : G)) := by
  obtain ⟨h, hh⟩ := hc
  let K := R.compactToUnits.range
  have hK := R.isCompact_compactToUnits_range
  have hform := R.isInvariantPositiveForm_compactToUnits_range
  let T := (h.toSubmodule ⊓ R.realKAlgebra.toSubmodule).map R.lieAlgebra.toSubmodule.subtype
  have hT : IsMaximalCommutative (lieSubmodule K hK.isClosed) T :=
    isMaximalCommutative_inf_realKAlgebra hh.isEllipticCartan
  obtain ⟨X, hX, heX⟩ := subset_expUnit_image_of_isCompact hform le_rfl hK
    R.isConnected_compactToUnits_range (show R.compactToUnits k ∈ K from ⟨k, rfl⟩)
  obtain ⟨_, ⟨j, rfl⟩, hY⟩ := exists_conj_mem_of_isCompact hform le_rfl hK hT hX
  obtain ⟨Y, hYH, hYval⟩ := hY
  let b := (j : G) * k * (j : G)⁻¹
  have hb : R.IsRegular b := (R.isRegular_conjugate_iff (j : G) (k : G)).mpr hk
  have heY : R.exp Y = b := by
    apply R.toUnits_injective
    have he : R.toUnits (R.exp Y) = expUnit A (Y : A) := by
      apply Units.ext
      rw [R.coe_toUnits_exp, coe_expUnit]
    change (Y : A) = _ at hYval
    change R.toUnits (R.exp Y) = R.toUnits ((j : G) * k * (j : G)⁻¹)
    rw [he, hYval, expUnit_conj, heX, map_mul, map_mul, map_inv]
    rfl
  have hfix (W : R.lieAlgebra) (hW : W ∈ h) : R.adjoint b W = W := by
    rw [← heY]
    apply (R.adjoint_eq_self_iff_commute _ W).mpr
    rw [R.coe_toUnits_exp]
    exact (R.commute_of_mem_thetaStableCartan hh.isThetaStableCartan hYH.1 hW).exp_left
  have hbf := R.fixedSubalgebra_eq_of_isRegular_of_adjoint_fixes hb hh.1 hfix
  have hkle : R.fixedSubalgebra (k : G) ≤ R.realKAlgebra := by
    intro Z hZ
    have hJ : R.adjoint (j : G) Z ∈ h := by
      rw [← hbf, R.mem_fixedSubalgebra]
      change R.adjoint ((j : G) * k * (j : G)⁻¹) (R.adjoint (j : G) Z) = _
      rw [map_mul, map_mul, map_inv, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
      change R.adjoint (j : G) (R.adjoint (k : G) ((R.adjoint (j : G)).symm
        (R.adjoint (j : G) Z))) = _
      rw [LinearEquiv.symm_apply_apply, R.mem_fixedSubalgebra.mp hZ]
    have hKZ := R.maximalCompactAdjoint_mem_realKAlgebra j⁻¹
      (show R.maximalCompactAdjoint j Z ∈ R.realKAlgebra from hh.2 hJ)
    change R.adjoint ((j : G)⁻¹) (R.adjoint (j : G) Z) ∈ R.realKAlgebra at hKZ
    rw [map_inv] at hKZ
    change (R.adjoint (j : G)).symm (R.adjoint (j : G) Z) ∈ R.realKAlgebra at hKZ
    simpa only [LinearEquiv.symm_apply_apply] using hKZ
  exact ⟨R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hk, hkle⟩

/-- The Cartan subgroup of a compact Cartan subalgebra lies in the maximal compact subgroup. -/
theorem cartanSubgroup_mem_maximalCompact_of_isCompactCartan
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCompactCartan h)
    (t : R.cartanSubgroup h) : (t : G) ∈ R.maximalCompact := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar hh.isThetaStableCartan
  obtain ⟨⟨k, X⟩, rfl⟩ := e.surjective t
  have hX : (X : R.lieAlgebra) = 0 :=
    (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _
      (hh.2 X.property.1) X.property.2.1
  change ((e (k, X) : R.zeroGroup) : G) ∈ R.maximalCompact
  rw [he, hX, R.exp_zero, mul_one]
  exact k.property.2

/-- If the fixed Lie algebra of a compact element lies in the compact summand, any
conjugator sending it to another compact element lies in the maximal compact subgroup. -/
theorem mem_maximalCompact_of_conj_mem_of_fixedSubalgebra_le
    {a b g : G} (ha : a ∈ R.maximalCompact) (hb : b ∈ R.maximalCompact)
    (hfix : R.fixedSubalgebra a ≤ R.realKAlgebra) (hconj : g * a * g⁻¹ = b) :
    g ∈ R.maximalCompact := by
  obtain ⟨⟨k, X⟩, rfl⟩ := (cartanHomeomorph R).surjective g
  let ak : R.maximalCompact := ⟨a, ha⟩
  let bk : R.maximalCompact := ⟨b, hb⟩
  let Y : R.pSpace := ⟨R.adjoint a⁻¹ X, R.adjoint_mem_pSpace' ak⁻¹ X.property⟩
  have heL : cartanHomeomorph R (k * ak, Y) = cartanHomeomorph R (k, X) * a := by
    rw [cartanHomeomorph_apply, cartanHomeomorph_apply]
    change ((k : G) * a) * R.exp (R.adjoint a⁻¹ X) = ((k : G) * R.exp X) * a
    rw [R.exp_adjoint_eq]
    group
  have heR : cartanHomeomorph R (bk * k, X) = b * cartanHomeomorph R (k, X) := by
    rw [cartanHomeomorph_apply, cartanHomeomorph_apply]
    change (b * (k : G)) * R.exp X = b * ((k : G) * R.exp X)
    exact mul_assoc _ _ _
  have hconj' : cartanHomeomorph R (k, X) * a = b * cartanHomeomorph R (k, X) := by
    rw [← hconj, mul_assoc (cartanHomeomorph R (k, X) * a), inv_mul_cancel, mul_one]
  have hYX := congrArg Prod.snd ((cartanHomeomorph R).injective (heL.trans (hconj'.trans heR.symm)))
  have hYX' : R.adjoint a⁻¹ X = (X : R.lieAlgebra) := congrArg Subtype.val hYX
  have hXX : R.adjoint a X = (X : R.lieAlgebra) := by
    calc
      R.adjoint a X = R.adjoint a (R.adjoint a⁻¹ X) := congrArg (R.adjoint a) hYX'.symm
      _ = X := by
        rw [map_inv]
        exact (R.adjoint a).apply_symm_apply X
  have hX : (X : R.lieAlgebra) = 0 :=
    (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _
      (hfix (R.mem_fixedSubalgebra.mpr hXX)) X.property
  rw [cartanHomeomorph_apply, hX, R.exp_zero, mul_one]
  exact k.property

/-- A regular element of the maximal compact subgroup has compact centralizer if its fixed
Lie algebra lies in the compact summand. -/
theorem isEllipticRegular_of_isCompactCartan_fixedSubalgebra {k : R.maximalCompact}
    (hk : R.IsRegular (k : G)) (h : R.IsCompactCartan (R.fixedSubalgebra (k : G))) :
    R.IsEllipticRegular (k : G) := by
  let : T2Space G := R.t2Space
  refine ⟨hk, R.isCompact_maximalCompact.of_isClosed_subset
    ((isClosed_centralizer _).inter R.isClosed_zeroGroup) fun g hg => ?_⟩
  have hcomm := Subgroup.mem_centralizer_singleton_iff.mp hg.1
  exact R.mem_maximalCompact_of_conj_mem_of_fixedSubalgebra_le k.property k.property h.2
    (by rw [hcomm, mul_assoc, mul_inv_cancel, mul_one])

/-- Conjugation by an element of the zero group preserves elliptic regularity. -/
theorem isEllipticRegular_of_conj (g : R.zeroGroup) {a b : G}
    (hconj : (g : G) * a * (g : G)⁻¹ = b) (hb : R.IsEllipticRegular b) :
    R.IsEllipticRegular a := by
  let : T2Space G := R.t2Space
  refine ⟨(R.isRegular_conjugate_iff (g : G) a).mp (hconj.symm ▸ hb.1), ?_⟩
  let e := MulAut.conj (g : G)
  have he : e a = b := hconj
  have hec : Continuous e.symm := show Continuous (fun z : G => (g : G)⁻¹ * z * (g : G)) from
    (continuous_const.mul continuous_id).mul continuous_const
  exact (hb.2.image hec).of_isClosed_subset
    ((isClosed_centralizer _).inter R.isClosed_zeroGroup) (fun z hz => by
      have hcomm : e z ∈ Subgroup.centralizer ({b} : Set G) := by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        rw [← he, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp hz.1]
      exact ⟨e z, ⟨hcomm, R.zeroGroup.mul_mem (R.zeroGroup.mul_mem g.property hz.2)
        (R.zeroGroup.inv_mem g.property)⟩, e.symm_apply_apply z⟩)

private theorem isEllipticRegular_of_cartan_conj_mem_maximalCompact [ConnectedSpace R.zeroGroup]
    (hR : R.IsConnectedRealPoints) (hc : R.HasCompactCartan)
    {γ : R.zeroGroup} (hr : R.IsRegular (γ : G))
    (hh : R.IsCartanSubalgebra (R.fixedSubalgebra (γ : G)))
    (s : R.cartanSubgroup (R.fixedSubalgebra (γ : G))) (hsr : R.IsRegular (s : G))
    (g : R.zeroGroup) (k : R.maximalCompact)
    (hqs : g⁻¹ * (s : R.zeroGroup) * g = ⟨k, R.maximalCompact_le_zeroGroup k.property⟩) :
    R.IsEllipticRegular (γ : G) := by
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  let h := R.fixedSubalgebra (γ : G)
  have hqsG : (g : G)⁻¹ * (s : G) * (g : G) = (k : G) := congrArg Subtype.val hqs
  have hqsG' : (g : G)⁻¹ * (s : G) * ((g : G)⁻¹)⁻¹ = (k : G) := by
    rw [inv_inv, hqsG]
  have hkr : R.IsRegular (k : G) :=
    hqsG' ▸ (R.isRegular_conjugate_iff (g : G)⁻¹ (s : G)).mpr hsr
  have hk := R.isCompactCartan_fixedSubalgebra_of_isRegular_maximalCompact hR hc hkr
  have hmap (z : R.cartanSubgroup h) :
      g⁻¹ * (z : R.zeroGroup) * g ∈ R.cartanSubgroup (R.conjSubalgebra (g : G)⁻¹ h) := by
    change g⁻¹ * (z : R.zeroGroup) * g ∈
      R.cartanSubgroup (R.conjSubalgebra ((g⁻¹ : R.zeroGroup) : G) h)
    rw [R.cartanSubgroup_conjSubalgebra]
    refine ⟨z, z.property, ?_⟩
    change g⁻¹ * (z : R.zeroGroup) * (g⁻¹)⁻¹ = _
    rw [inv_inv]
  have hfix : R.conjSubalgebra (g : G)⁻¹ h = R.fixedSubalgebra (k : G) :=
    R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR (g := k₀) hkr
      (R.isCartanSubalgebra_conjSubalgebra _ hh) (by
        change (⟨k, R.maximalCompact_le_zeroGroup k.property⟩ : R.zeroGroup) ∈ _
        rw [← hqs]
        exact hmap s)
  let γH : R.cartanSubgroup h := ⟨γ, R.mem_cartanSubgroup_fixedSubalgebra γ⟩
  have hγ' := hmap γH
  rw [hfix] at hγ'
  let t : R.cartanSubgroup (R.fixedSubalgebra (k : G)) := ⟨g⁻¹ * γ * g, hγ'⟩
  let j : R.maximalCompact := ⟨t, R.cartanSubgroup_mem_maximalCompact_of_isCompactCartan hk t⟩
  have hconj : (g : G)⁻¹ * (γ : G) * ((g : G)⁻¹)⁻¹ = (j : G) := by
    rw [inv_inv]
    rfl
  have hjr : R.IsRegular (j : G) :=
    hconj ▸ (R.isRegular_conjugate_iff (g : G)⁻¹ (γ : G)).mpr hr
  exact R.isEllipticRegular_of_conj g⁻¹ hconj
    (R.isEllipticRegular_of_isCompactCartan_fixedSubalgebra hjr
      (R.isCompactCartan_fixedSubalgebra_of_isRegular_maximalCompact hR hc hjr))

/-- A weight supported on the regular part of a nonelliptic element's Cartan subgroup has
zero fibre sum on the maximal compact subgroup. -/
theorem cartanFiberSum_eq_zero_on_maximalCompact [ConnectedSpace R.zeroGroup]
    (hR : R.IsConnectedRealPoints) (hc : R.HasCompactCartan)
    {γ : R.zeroGroup} (hr : R.IsRegular (γ : G)) (hγ : ¬ R.IsEllipticRegular (γ : G))
    (hh : R.IsCartanSubalgebra (R.fixedSubalgebra (γ : G))) (b : A → ℝ)
    (hb : ∀ t : R.cartanSubgroup (R.fixedSubalgebra (γ : G)),
      b (R.toUnits (t : G) : A) ≠ 0 → R.IsRegular (t : G))
    (k : R.maximalCompact) :
    R.cartanFiberSum hR hh b ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ = 0 := by
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  let h := R.fixedSubalgebra (γ : G)
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨⟨q, s⟩, hqs⟩
  change R.cartanConjOrbit hR hh (q, s) = k₀ at hqs
  by_contra hs
  have hsr := hb s hs
  obtain ⟨g, rfl⟩ := (leftQuotient_isOpenQuotientMap (R.cartanSubgroup h)).surjective q
  change R.cartanConjOrbit hR hh (Quotient.mk _ g, s) = k₀ at hqs
  rw [R.cartanConjOrbit_mk] at hqs
  exact hγ (R.isEllipticRegular_of_cartan_conj_mem_maximalCompact hR hc hr hh s hsr g k hqs)

end Langlands.RealReductive.RealReductiveGroup
