import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.CompactCartanSliceRoots

/-! # Commutativity of Cartan subgroups of a connected linear real reductive group

The joint commutator argument of `RegularAmbientCommutant` applies on a connected group
by analytic continuation. Only inclusion of the fixed algebra in the range of the
polynomial fixed-space map is needed at a regular point.
-/

noncomputable section

open Filter LinearMap Module Polynomial Set
open scoped Matrix Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private aeval_apply_of_mem_ker scaledAdjointDifference ker_scaledAdjointDifference
  natTrailingDegree_charpoly_scaledAdjointDifference from Langlands.Representation.RealReductive.RegularFixedCartan
open private jointCommutator jointCommutator_apply bracketRight bracketRight_apply
  det_mem_polynomialFunctions ambientCommutant_le_ker_jointCommutator_exp_smul
  finrank_ambientCommutant_conj from Langlands.Representation.RealReductive.RegularAmbientCommutant
open private exists_analytic_curve from Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull
open private finite_of_disjoint_kernels exp_smul_mul_exp_smul adjoint_exp_smul_eq_self_of_mem_cartan
  from Langlands.Representation.RealReductive.CartanRegularCurve

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "ι" => Fin (finrank ℝ R.lieAlgebra)
local notation "b" => Module.finBasis ℝ R.lieAlgebra
local notation "E" => (ι → A) × A

variable [ConnectedSpace G]

private theorem fixedSubalgebra_le_range_at_regular {g : G} (hg : R.IsRegular g) :
    (R.fixedSubalgebra g).toSubmodule ≤ LinearMap.range (R.adjointFixedSpaceMap g) := by
  let r := LieAlgebra.rank ℝ R.lieAlgebra
  have hr : (R.adjointDifference g).charpoly.natTrailingDegree = r := by
    apply le_antisymm _ (R.rank_le_natTrailingDegree_of_innerType R.isInnerType_of_connectedSpace g)
    apply natTrailingDegree_le_of_ne_zero
    change (R.adjointDifference g).charpoly.coeff (LieAlgebra.rank ℝ R.lieAlgebra) ≠ 0
    rwa [← R.weylDiscriminant_eq_coeff_adjointDifference_at_rank]
  let p := polynomialDivXPow (scaledAdjointDifference R g).charpoly r
  have hp : p.coeff 0 ≠ 0 := by
    dsimp only [p]
    rw [coeff_polynomialDivXPow, zero_add, ← hr, ← natTrailingDegree_charpoly_scaledAdjointDifference R]
    exact mt trailingCoeff_eq_zero.mp (scaledAdjointDifference R g).charpoly_monic.ne_zero
  intro X hX
  rw [← ker_scaledAdjointDifference R] at hX
  refine ⟨(p.coeff 0)⁻¹ • X, ?_⟩
  change aeval (scaledAdjointDifference R g) p _ = _
  rw [map_smul, aeval_apply_of_mem_ker _ p hX, inv_smul_smul₀ hp]

private theorem ker_jointCommutator_le_of_connected
    {g : G} (hg : R.IsRegular g) :
    ker (jointCommutator R (R.toUnits g : A)) ≤ R.ambientCommutant (R.fixedSubalgebra g) := by
  intro a ha
  have h := R.fixedSubalgebra_le_range_at_regular hg
  rw [R.mem_ambientCommutant]
  intro X hX
  change X ∈ (R.fixedSubalgebra g).toSubmodule at hX
  obtain ⟨Y, rfl⟩ := LinearMap.mem_range.mp (h hX)
  rw [LinearMap.mem_ker, jointCommutator_apply R, Prod.mk_eq_zero] at ha
  have hb (i : ι) : ⁅(R.adjointFixedSpaceMap g (b i) : A), a⁆ = 0 := congrFun ha.1 i
  apply sub_eq_zero.mp
  change bracketRight R a (R.adjointFixedSpaceMap g Y) = 0
  have hY := congrArg (fun Z => bracketRight R a (R.adjointFixedSpaceMap g Z)) ((b).sum_repr Y)
  rw [← hY]
  simp only [map_sum, map_smul, bracketRight_apply, hb, smul_zero, Finset.sum_const_zero]

private theorem polynomial_eq_zero_of_connected_near
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (X₀ : R.lieAlgebra)
    (hsmall : ∀ᶠ X in 𝓝 X₀, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      p (R.toUnits (R.exp (t • X)) : A) = 0) :
    ∀ g : G, p (R.toUnits g : A) = 0 := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := moduleNormedRing_completeSpace A
  let f (X : R.lieAlgebra) := p (R.toUnits (R.exp X) : A)
  have hnear : ∀ᶠ X in 𝓝 X₀, f X = 0 := hsmall.mono fun X hx => by
    let c (t : ℝ) : A := (R.toUnits (R.exp (t • X)) : A)
    have hc : AnalyticOnNhd ℝ c univ := by
      intro t _
      simp only [c, R.coe_toUnits_exp, SetLike.val_smul]
      exact (NormedSpace.exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
    have he := (analyticOnNhd_comp_of_mem_polynomialFunctions hc hp).eq_of_frequently_eq
      analyticOnNhd_const hx.frequently
    simpa only [f, c, one_smul] using congrFun he 1
  have hall (Y : R.lieAlgebra) : f Y = 0 := by
    let L (t : ℝ) := X₀ + t • (Y - X₀)
    let c (t : ℝ) : A := (R.toUnits (R.exp (L t)) : A)
    have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL₀ : L 0 = X₀ := by simp [L]
    have hz : ∀ᶠ t : ℝ in 𝓝 0, p (c t) = 0 :=
      hL.continuousAt.eventually (hL₀.symm ▸ hnear)
    have hc : AnalyticOnNhd ℝ c univ := by
      intro t _
      simp only [c, L, R.coe_toUnits_exp, AddMemClass.coe_add, SetLike.val_smul]
      exact (NormedSpace.exp_analytic _).comp
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have he := (analyticOnNhd_comp_of_mem_polynomialFunctions hc hp).eq_of_eventuallyEq
      analyticOnNhd_const hz
    simpa [f, c, L, add_sub_cancel] using congrFun he 1
  intro g
  have hgr : R.rangeEquiv g ∈ connectedComponent (1 : R.toUnits.range) := by
    have hg : g ∈ connectedComponent (1 : G) :=
      by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
    have he := R.rangeEquiv.continuous.image_connectedComponent_subset 1
      (mem_image_of_mem R.rangeEquiv hg)
    change R.rangeEquiv g ∈ connectedComponent (R.rangeEquiv 1) at he
    simpa only [map_one] using he
  obtain ⟨c, hc, hc0, hc1, hca⟩ :=
    exists_analytic_curve R.isExpLieAlgebra (R.rangeEquiv g) hgr
  let e := R.expChart 1
  let := R.expChartedSpace
  have he : (1 : G) ∈ e.source := ChartedSpace.mem_chart_source _
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, R.rangeEquiv.symm (c t) ∈ e.source := by
    apply (R.rangeEquiv.symm.continuous.comp hc).continuousAt
    apply e.open_source.mem_nhds
    change R.rangeEquiv.symm (c 0) ∈ e.source
    simpa only [hc0, map_one] using he
  have hz : ∀ᶠ t : ℝ in 𝓝 0, p (((c t : R.toUnits.range) : Aˣ) : A) = 0 := by
    filter_upwards [hnear] with t ht
    let x := R.rangeEquiv.symm (c t)
    have hx : x = R.exp (e x) := calc
      x = e.symm (e x) := (e.left_inv ht).symm
      _ = R.exp (e x) := by
        change (R.expChart 1).symm (e x) = _
        rw [R.expChart_symm_apply, one_mul]
    rw [← R.toUnits_rangeEquiv_symm (c t), show R.rangeEquiv.symm (c t) = x from rfl, hx]
    exact hall _
  have ha : AnalyticOnNhd ℝ (fun t => (((c t : R.toUnits.range) : Aˣ) : A)) univ :=
    fun t _ => hca t
  have h := (analyticOnNhd_comp_of_mem_polynomialFunctions ha hp).eq_of_eventuallyEq
    analyticOnNhd_const hz
  simpa only [hc1, R.coe_rangeEquiv] using congrFun h 1

/-- An ambient element commuting with the fixed Lie algebra of a regular element
commutes with the regular element itself. -/
theorem commute_of_mem_ambientCommutant_of_connected
    {g : G} (hg : R.IsRegular g) {a : A} (ha : a ∈ R.ambientCommutant (R.fixedSubalgebra g)) :
    Commute (R.toUnits g : A) a := by
  let h := R.fixedSubalgebra g
  let T := jointCommutator R (R.toUnits g : A)
  suffices hk : ker T = R.ambientCommutant h by
    have he := LinearMap.mem_ker.mp (hk.symm ▸ ha : a ∈ ker T)
    change jointCommutator R (R.toUnits g : A) a = 0 at he
    rw [jointCommutator_apply R, Prod.mk_eq_zero] at he
    exact sub_eq_zero.mp he.2
  have hh : R.IsCartanSubalgebra h := R.isCartanSubalgebra_fixedSubalgebra_of_innerType R.isInnerType_of_connectedSpace hg
  obtain ⟨X₀, hX₀⟩ := R.cartanRegularElements_nonempty hh
  have hele := R.ker_jointCommutator_le_of_connected hg
  by_contra hne
  have hlt : finrank ℝ (ker T) < finrank ℝ (R.ambientCommutant h) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hele hne)
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨W, hW⟩ := (LinearMap.range T).exists_isCompl
  let proj := (LinearMap.range T).projectionOnto W hW
  let F (x : A) := proj.comp ((jointCommutator R x).comp s)
  let p (x : A) := (F x).det
  have hp := det_mem_polynomialFunctions R proj s
  have hzero : p (R.toUnits g) = 0 :=
    R.polynomial_eq_zero_of_connected_near hp X₀ (by
      filter_upwards [R.eventually_exists_conjSubalgebra_eq_engel
        R.isInnerType_of_connectedSpace hh hX₀] with X hX
      obtain ⟨k, hk⟩ := hX.2
      filter_upwards [ambientCommutant_le_ker_jointCommutator_exp_smul R hX.1] with t ht
      let x : A := R.toUnits (R.exp (t • X))
      let U := jointCommutator R x
      have hdim : finrank ℝ (R.ambientCommutant (LieSubalgebra.engel ℝ X)) ≤
          finrank ℝ (ker U) := Submodule.finrank_mono ht
      rw [← hk, finrank_ambientCommutant_conj R] at hdim
      have hd : finrank ℝ (LinearMap.range U) < finrank ℝ (LinearMap.range T) := by
        have hU := U.finrank_range_add_finrank_ker
        have hT := T.finrank_range_add_finrank_ker
        omega
      change (F x).det = 0
      by_contra hn
      have hinj : Function.Injective (F x) := LinearMap.ker_eq_bot.mp
        (of_not_not fun hker => hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker))
      have hsurj := LinearMap.injective_iff_surjective.mp hinj
      have hproj : Function.Surjective (proj.comp (LinearMap.range U).subtype) := by
        intro y
        obtain ⟨z, hz⟩ := hsurj y
        exact ⟨⟨U (s z), mem_range_self U (s z)⟩, hz⟩
      exact (not_le_of_gt hd) (LinearMap.finrank_le_finrank_of_surjective hproj)) g
  have hid : F (R.toUnits g) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have he : T (s y) = (y : E) := congrArg Subtype.val (DFunLike.congr_fun hs y)
    change proj (T (s y)) = y
    rw [he]
    exact Submodule.projectionOnto_apply_left hW y
  exact one_ne_zero (by simpa only [p, hid, LinearMap.det_id] using hzero)

omit [ConnectedSpace G] in
/-- In the direction of a Lie regular element of a Cartan, each sufficiently small
nonzero perturbation of a member of its Cartan subgroup is regular. -/
theorem eventually_isRegular_mul_cartanExp {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h)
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
    rw [map_mul, LinearEquiv.mul_apply, adjoint_exp_smul_eq_self_of_mem_cartan R hh hX.1 hY,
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
      rw [exp_smul_mul_exp_smul R, exp_smul_mul_exp_smul R, add_comm s t]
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
      rw [mul_assoc, exp_smul_mul_exp_smul R, show s + (t - s) = t by ring]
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
  rw [R.weylDiscriminant_eq_coeff_adjointDifference_at_rank, ← htrail]
  exact mt Polynomial.trailingCoeff_eq_zero.mp (B t).charpoly_monic.ne_zero

/-- The Cartan subgroup is abelian under topological connectedness. -/
theorem commute_of_mem_cartanSubgroup_of_connected
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    {x y : R.zeroGroup} (hx : x ∈ R.cartanSubgroup h) (hy : y ∈ R.cartanSubgroup h) :
    Commute x y := by
  obtain ⟨X, hX, hX0⟩ := R.exists_cartanRegularElement_mem_lieZeroGroup R.isInnerType_of_connectedSpace hh
  obtain ⟨t, ht⟩ := (R.eventually_isRegular_mul_cartanExp hh hx hX).exists
  let z : R.zeroGroup := ⟨R.exp (t • X), hX0 t⟩
  have hz : z ∈ R.cartanSubgroup h := R.mem_cartanSubgroup.mpr fun _ hY =>
    adjoint_exp_smul_eq_self_of_mem_cartan R hh hX.1 hY t
  have he : h = R.fixedSubalgebra ((x * z : R.zeroGroup) : G) :=
    eq_fixedSubalgebra_of_isRegular_of_le ht hh fun Y hY => R.mem_fixedSubalgebra.mpr
      (R.mem_cartanSubgroup.mp ((R.cartanSubgroup h).mul_mem hx hz) Y hY)
  have hY : (R.toUnits (y : G) : A) ∈ R.ambientCommutant (R.fixedSubalgebra ((x * z : R.zeroGroup) : G)) := by
    rw [← he, R.mem_ambientCommutant]
    intro Z hZ
    exact ((R.adjoint_eq_self_iff_commute _ _).mp ((R.mem_cartanSubgroup.mp hy) Z hZ)).symm
  have hc : Commute (x * z) y := by
    apply Subtype.ext
    apply R.toUnits_injective
    apply Units.ext
    simpa only [Subgroup.coe_mul, map_mul, Units.val_mul] using
      (R.commute_of_mem_ambientCommutant_of_connected (g := (x * z : R.zeroGroup)) ht hY).eq
  have hyz : y * z = z * y := by
    apply Subtype.ext
    exact mul_inv_eq_iff_eq_mul.mp ((R.exp_adjoint_eq (y : G) (t • X)).symm.trans
      (congrArg R.exp (R.mem_cartanSubgroup.mp hy _ (h.smul_mem t hX.1))))
  change x * y = y * x
  suffices x * y * z = y * x * z from mul_right_cancel this
  rw [mul_assoc, hyz, ← mul_assoc, hc.eq, mul_assoc]

/-- A commutative group structure on any Cartan subgroup of a connected group. -/
@[instance_reducible]
def cartanSubgroupCommGroupOfConnected {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) : CommGroup (R.cartanSubgroup h) :=
  { (inferInstance : Group (R.cartanSubgroup h)) with
    mul_comm := fun x y =>
      Subtype.ext (R.commute_of_mem_cartanSubgroup_of_connected hh x.2 y.2).eq }

end Langlands.RealReductive.RealReductiveGroup
