import Langlands.Representation.RealReductive.RegularAmbientCommutant
import Mathlib.Algebra.Ring.Commute

/-! # Regular perturbations in Cartan subgroups -/

noncomputable section

open Filter LinearMap Module Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

private theorem finite_of_disjoint_kernels {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (B : ι → Module.End ℝ E)
    (hW : ∀ i, ∀ x ∈ W, B i x ∈ W) (hcomm : Pairwise fun i j => Commute (B i) (B j))
    (hd : Pairwise fun i j => Disjoint (W ⊓ ker (B i)) (ker (B j)))
    (hne : ∀ i, W ⊓ ker (B i) ≠ ⊥) : Finite ι := by
  classical
  have zero_of_sum_zero (s : Finset ι) (v : ι → E)
      (hv : ∀ i ∈ s, v i ∈ W ⊓ ker (B i)) (hs : ∑ i ∈ s, v i = 0) :
      ∀ i ∈ s, v i = 0 := by
    induction s using Finset.induction_on generalizing v with
    | empty => simp
    | @insert j s hj ih =>
      have hjv := (hv j (Finset.mem_insert_self j s)).2
      have hsum : ∑ i ∈ s, B j (v i) = 0 := by
        simpa only [Finset.sum_insert hj, map_add, map_sum, map_zero, mem_ker.mp hjv, zero_add]
          using congrArg (B j) hs
      have hmem (i : ι) (hi : i ∈ s) : B j (v i) ∈ W ⊓ ker (B i) := by
        have hvi := hv i (Finset.mem_insert_of_mem hi)
        have hneij : i ≠ j := fun h => hj (h ▸ hi)
        refine ⟨hW j _ hvi.1, mem_ker.mpr ?_⟩
        rw [← Module.End.mul_apply, (hcomm hneij).eq, Module.End.mul_apply,
          mem_ker.mp hvi.2, map_zero]
      have hz (i : ι) (hi : i ∈ s) : v i = 0 :=
        Submodule.disjoint_def.mp (hd (show i ≠ j from fun h => hj (h ▸ hi))) _
          (hv i (Finset.mem_insert_of_mem hi))
          (mem_ker.mpr (ih _ hmem hsum i hi))
      rw [Finset.sum_insert hj, Finset.sum_eq_zero hz, add_zero] at hs
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hs
      · exact hz i hi
  choose v hv hv0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hne i)
  have hli : LinearIndependent ℝ v := linearIndependent_iff'.mpr fun s c hs i hi =>
    (smul_eq_zero.mp (zero_of_sum_zero s _ (fun j _ => (W ⊓ ker (B j)).smul_mem _ (hv j))
      hs i hi)).resolve_right (hv0 i)
  exact hli.finite

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exp_smul_mul_exp_smul (X : R.lieAlgebra) (s t : ℝ) :
    R.exp (s • X) * R.exp (t • X) = R.exp ((s + t) • X) := by
  rw [add_smul, R.exp_add_of_commute]
  simpa only [SetLike.val_smul] using ((Commute.refl (X : A)).smul_left s).smul_right t

private theorem adjoint_exp_smul_eq_self_of_mem_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X Y : R.lieAlgebra} (hX : X ∈ h) (hY : Y ∈ h)
    (t : ℝ) : R.adjoint (R.exp (t • X)) Y = Y := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [R.coe_toUnits_exp, SetLike.val_smul]
  exact ((R.commute_of_mem_cartan hh hX hY).smul_left t).exp_left

/-- In the direction of a Lie regular element of a Cartan, each sufficiently small
nonzero perturbation of a member of its Cartan subgroup is regular. -/
theorem eventually_isRegular_mul_exp_smul {h : LieSubalgebra ℝ R.lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    {g : R.zeroGroup} (hg : g ∈ R.cartanSubgroup h)
    {X : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements h) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, R.IsRegular ((g : G) * R.exp (t • X)) := by
  classical
  let f (t : ℝ) := (g : G) * R.exp (t • X)
  let B (t : ℝ) := R.adjointDifference (f t)
  let T := LieAlgebra.ad ℝ R.lieAlgebra X
  let W := LinearMap.range T
  have hc : IsCompl W h.toSubmodule := R.isCompl_range_ad_of_mem_cartanRegularElements hh hX
  have hfix (t : ℝ) {Y : R.lieAlgebra} (hY : Y ∈ h) : R.adjoint (f t) Y = Y := by
    dsimp only [f]
    rw [map_mul, LinearEquiv.mul_apply, R.adjoint_exp_smul_eq_self_of_mem_cartan hh hX.1 hY,
      (R.mem_cartanSubgroup.mp hg) Y hY]
  have hK (t : ℝ) : h.toSubmodule ≤ ker (B t) := by
    intro Y hY
    exact mem_ker.mpr (sub_eq_zero.mpr (hfix t hY))
  have hRange (t : ℝ) : LinearMap.range (B t) ≤ W := by
    rintro _ ⟨Y, rfl⟩
    have hY : Y ∈ W ⊔ h.toSubmodule := hc.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp hY
    rw [map_add, mem_ker.mp (hK t hV), add_zero]
    obtain ⟨Z, rfl⟩ := hU
    change R.adjoint (f t) (T Z) - T Z ∈ W
    refine W.sub_mem ⟨R.adjoint (f t) Z, ?_⟩ (mem_range_self T Z)
    change ⁅X, R.adjoint (f t) Z⁆ = R.adjoint (f t) ⁅X, Z⁆
    rw [R.adjoint_lie, hfix t hX.1]
  have hgexp (t : ℝ) : Commute (g : G) (R.exp (t • X)) := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    have hx := (R.adjoint_eq_self_iff_commute _ _).mp ((R.mem_cartanSubgroup.mp hg) X hX.1)
    change (g : G) * R.exp (t • X) = R.exp (t • X) * (g : G)
    apply R.toUnits_injective
    apply Units.ext
    simpa only [map_mul, Units.val_mul, R.coe_toUnits_exp, SetLike.val_smul] using
      ((hx.smul_right t).exp_right).eq
  have hcomm (s t : ℝ) : Commute (B s) (B t) := by
    have he : Commute (R.exp (s • X)) (R.exp (t • X)) := by
      change R.exp (s • X) * R.exp (t • X) = R.exp (t • X) * R.exp (s • X)
      rw [R.exp_smul_mul_exp_smul, R.exp_smul_mul_exp_smul, add_comm s t]
    have hf : Commute (f s) (f t) :=
      ((Commute.refl (g : G)).mul_right (hgexp t)).mul_left
        ((hgexp s).symm.mul_right he)
    have ha : Commute (R.adjoint (f s)).toLinearMap (R.adjoint (f t)).toLinearMap := by
      apply LinearMap.ext
      intro Y
      change R.adjoint (f s) (R.adjoint (f t) Y) = R.adjoint (f t) (R.adjoint (f s) Y)
      rw [← LinearEquiv.mul_apply, ← map_mul, hf.eq, map_mul, LinearEquiv.mul_apply]
    exact (ha.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → R.fixedSubalgebra (R.exp (t • X)) = h := by
    apply eventually_nhdsWithin_iff.mp
    exact (R.eventually_fixedSubalgebra_exp_smul_of_mem_lieRegularSet
      (R.mem_lieRegularSet_of_mem_cartanRegularElements hh hX)).mono fun _ ht => ht.1.trans hX.2
  obtain ⟨ε, hε, hεfix⟩ := Metric.eventually_nhds_iff.mp hnear
  let I := Ioo (-(ε / 2)) (ε / 2)
  have hjoint {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hne : t ≠ s) :
      Disjoint (W ⊓ ker (B t)) (ker (B s)) := by
    apply Submodule.disjoint_def.mpr
    intro Y hY hYs
    have hεdist : dist (t - s) 0 < ε := by
      change -(ε / 2) < s ∧ s < ε / 2 at hs
      change -(ε / 2) < t ∧ t < ε / 2 at ht
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have he : f s * R.exp ((t - s) • X) = f t := by
      dsimp only [f]
      rw [mul_assoc, R.exp_smul_mul_exp_smul, show s + (t - s) = t by ring]
    have htY : R.adjoint (f t) Y = Y := sub_eq_zero.mp (mem_ker.mp hY.2)
    have hsY : R.adjoint (f s) Y = Y := sub_eq_zero.mp (mem_ker.mp hYs)
    have hYfix : Y ∈ R.fixedSubalgebra (R.exp ((t - s) • X)) := by
      apply R.mem_fixedSubalgebra.mpr
      apply (R.adjoint (f s)).injective
      rw [← LinearEquiv.mul_apply, ← map_mul, he, htY, hsY]
    rw [hεfix hεdist (sub_ne_zero.mpr hne)] at hYfix
    exact Submodule.disjoint_def.mp hc.disjoint _ hY.1 hYfix
  let bad : Set ℝ := {t | t ∈ I ∧ t ≠ 0 ∧ W ⊓ ker (B t) ≠ ⊥}
  have hfin : bad.Finite := by
    let : Finite bad := finite_of_disjoint_kernels W (fun t : bad => B t)
      (fun t _ _ => hRange t (mem_range_self _ _))
      (fun s t _ => hcomm s t)
      (fun t s hne => hjoint s.property.1 t.property.1 (fun he => hne (Subtype.ext he)))
      (fun t => t.property.2.2)
    exact Set.toFinite bad
  have havoid : badᶜ ∈ 𝓝 (0 : ℝ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (by simp [bad])
  have hI : I ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds havoid, mem_nhdsWithin_of_mem_nhds hI,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)] with t hgood ht ht0
  have hd : Disjoint W (ker (B t)) := disjoint_iff.mpr (by
    by_contra hn
    exact hgood ⟨ht, ht0, hn⟩)
  have hk : ker (B t) = h.toSubmodule := by
    apply le_antisymm ?_ (hK t)
    intro Y hY
    have hsup : Y ∈ W ⊔ h.toSubmodule := hc.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨U, hU, V, hV, rfl⟩ := Submodule.mem_sup.mp hsup
    have hUker := (ker (B t)).sub_mem hY (hK t hV)
    rw [add_sub_cancel_right] at hUker
    rw [Submodule.disjoint_def.mp hd _ hU hUker, zero_add]
    exact hV
  have hcompl : IsCompl (LinearMap.range (B t)) (ker (B t)) :=
    (Submodule.isCompl_iff_disjoint _ _ (B t).finrank_range_add_finrank_ker.ge).mpr
      (hd.mono_left (hRange t))
  have htrail : (B t).charpoly.natTrailingDegree = LieAlgebra.rank ℝ R.lieAlgebra := by
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq,
      ← ker_eq_maxGenEigenspace_zero_of_isCompl _ hcompl, hk]
    exact R.finrank_cartan_eq_rank hh
  change R.weylDiscriminant (f t) ≠ 0
  rw [R.weylDiscriminant_eq_coeff_charpoly_adjointDifference_rank hR, ← htrail]
  exact mt Polynomial.trailingCoeff_eq_zero.mp (B t).charpoly_monic.ne_zero

/-- Subtracting a split central vector gives a regular Cartan direction in the zero Lie algebra. -/
theorem exists_cartanRegularElement_mem_lieZeroGroup (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h) :
    ∃ X ∈ R.cartanRegularElements h, X ∈ R.lieZeroGroup := by
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
  obtain ⟨Y, hY, hXY⟩ := R.exists_sub_mem_lieZeroGroup hI X
  have hYlie (Z : R.lieAlgebra) : ⁅Y, Z⁆ = 0 := by
    apply Subtype.ext
    change (Y : A) * (Z : A) - (Z : A) * (Y : A) = 0
    exact sub_eq_zero.mpr (R.commute_of_mem_lieSplitComponent hY Z).eq
  have hYh : Y ∈ h := by
    rw [← hh.self_normalizing]
    exact (h.mem_normalizer_iff Y).mpr fun Z _ => (hYlie Z).symm ▸ h.zero_mem
  have had : LieAlgebra.ad ℝ R.lieAlgebra (X - Y) = LieAlgebra.ad ℝ R.lieAlgebra X := by
    have hzero : LieAlgebra.ad ℝ R.lieAlgebra Y = 0 := LinearMap.ext hYlie
    rw [map_sub, hzero, sub_zero]
  refine ⟨X - Y, ⟨h.sub_mem hX.1 hYh, ?_⟩, hXY⟩
  rw [← hX.2]
  ext Z
  simp only [LieSubalgebra.mem_engel_iff, had]

/-- Every point of a Cartan subgroup is approached inside it by an exponential curve
of regular elements. -/
theorem exists_eventually_isRegular_cartanSubgroup_curve (hR : R.IsConnectedRealPoints)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h) (g : R.cartanSubgroup h) :
    ∃ c : ℝ → R.cartanSubgroup h, Continuous c ∧ c 0 = g ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, R.IsRegular (((c t : R.zeroGroup)) : G) := by
  obtain ⟨X, hX, hX0⟩ :=
    R.exists_cartanRegularElement_mem_lieZeroGroup (connectedRealPointsInnerType A G R hR) hh
  let c0 (t : ℝ) : R.zeroGroup :=
    (g : R.zeroGroup) * ⟨R.exp (t • X), hX0 t⟩
  have hc0 : Continuous c0 :=
    continuous_const.mul ((R.continuous_exp.comp (continuous_id.smul continuous_const)).subtype_mk _)
  have hmem (t : ℝ) : c0 t ∈ R.cartanSubgroup h :=
    (R.cartanSubgroup h).mul_mem g.property
      (R.mem_cartanSubgroup.mpr fun _ hY => R.adjoint_exp_smul_eq_self_of_mem_cartan hh hX.1 hY t)
  let c (t : ℝ) : R.cartanSubgroup h := ⟨c0 t, hmem t⟩
  refine ⟨c, hc0.subtype_mk _, ?_, R.eventually_isRegular_mul_exp_smul hR hh g.property hX⟩
  apply Subtype.ext
  change c0 0 = (g : R.zeroGroup)
  apply Subtype.ext
  change ((g : R.zeroGroup) : G) * R.exp ((0 : ℝ) • X) = ((g : R.zeroGroup) : G)
  simp

/-- Each connected component of a Cartan subgroup contains a regular element. -/
theorem exists_isRegular_mem_cartanSubgroup_connectedComponent (hR : R.IsConnectedRealPoints)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h) (g : R.cartanSubgroup h) :
    ∃ y ∈ connectedComponent g, R.IsRegular (((y : R.zeroGroup)) : G) := by
  obtain ⟨c, hc, h0, hreg⟩ := R.exists_eventually_isRegular_cartanSubgroup_curve hR hh g
  obtain ⟨t, ht⟩ := hreg.exists
  exact ⟨c t, h0 ▸ hc.image_connectedComponent_subset 0 ⟨t, by simp, rfl⟩, ht⟩

private theorem commute_of_isRegular_mem_cartanSubgroup (hR : R.IsConnectedRealPoints)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    {x y : R.zeroGroup} (hx : x ∈ R.cartanSubgroup h) (hreg : R.IsRegular (x : G))
    (hy : y ∈ R.cartanSubgroup h) : Commute x y := by
  have he := R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hreg hh hx
  have hY : (R.toUnits (y : G) : A) ∈ R.ambientCommutant (R.fixedSubalgebra (x : G)) := by
    rw [← he, R.mem_ambientCommutant]
    intro Z hZ
    exact ((R.adjoint_eq_self_iff_commute _ _).mp ((R.mem_cartanSubgroup.mp hy) Z hZ)).symm
  have hc := R.commute_of_mem_ambientCommutant_fixedSubalgebra hR hreg hY
  change x * y = y * x
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  simpa only [Subgroup.coe_mul, map_mul, Units.val_mul] using hc.eq

/-- Cartan subgroups of groups with connected real points are commutative. -/
theorem commute_of_mem_cartanSubgroup (hR : R.IsConnectedRealPoints)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    {x y : R.zeroGroup} (hx : x ∈ R.cartanSubgroup h) (hy : y ∈ R.cartanSubgroup h) :
    Commute x y := by
  let := moduleNormedRing A
  let : T2Space G := R.isEmbedding.t2Space
  obtain ⟨c, hc, h0, hreg⟩ :=
    R.exists_eventually_isRegular_cartanSubgroup_curve hR hh ⟨x, hx⟩
  let f : ℝ → R.zeroGroup := fun t => c t
  have hf : Continuous f := continuous_subtype_val.comp hc
  have hf0 : f 0 = x := congrArg Subtype.val h0
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 x) :=
    hf0 ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hclosed : IsClosed {z : R.zeroGroup | z * y = y * z} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  exact hclosed.mem_of_tendsto hlim <| hreg.mono fun t ht =>
    (R.commute_of_isRegular_mem_cartanSubgroup hR hh (c t).property ht hy).eq

end Langlands.RealReductive.RealReductiveGroup
