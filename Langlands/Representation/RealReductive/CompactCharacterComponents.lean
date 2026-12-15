import Langlands.Representation.RealReductive.CompactCharacterWeylSum
import Langlands.Representation.RealReductive.CompactCartanWeylLinearAction

/-! # Compact normalizer actions by components and the connected Weyl group -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {t : LieSubalgebra ℝ R.lieAlgebra}
variable (ht : R.IsCompactCartan t)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "N" => weylNormalizer H (R.compactCartanSubgroup t)
local notation "J" => R.compactWeylGroup t

theorem coe_discreteSeriesWeylInverse_mk (n : N) (x : t) :
    (discreteSeriesWeylInverse ht (QuotientGroup.mk n) x : R.lieAlgebra) =
      R.adjoint (n : G)⁻¹ x := by
  let j : J := QuotientGroup.mk n
  have he (i : J) : (discreteSeriesWeylInverse ht i x : R.lieAlgebra) =
      (R.compactWeylOnCartan ht i⁻¹ x : R.lieAlgebra) := by
    rw [discreteSeriesWeylInverse, R.coe_cartanConjLieEquiv_symm]
    conv_rhs => rw [← show (QuotientGroup.mk i.out : J) = i from Quotient.out_eq' i,
      ← QuotientGroup.mk_inv]
    rfl
  rw [he, ← QuotientGroup.mk_inv]
  rfl

theorem discreteSeriesWeylInverse_injective : Function.Injective (discreteSeriesWeylInverse ht) := by
  intro i j he
  obtain ⟨m,rfl⟩ := QuotientGroup.mk_surjective i
  obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective j
  have hfix (x : t) : R.adjoint ((m : G) * (n : G)⁻¹) x = x := by
    rw [map_mul, LinearEquiv.mul_apply, ← coe_discreteSeriesWeylInverse_mk ht n, ← he,
      coe_discreteSeriesWeylInverse_mk, R.adjoint_adjoint_inv]
  rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    QuotientGroup.eq_one_iff, weylConjugation_ker]
  refine ⟨(m * n⁻¹ : N).property.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro b hb
  obtain ⟨x,hx⟩ := compactCartanExponential R t ht ⟨b,hb⟩
  have h := congrArg R.exp (hfix x)
  rw [R.exp_adjoint_eq, hx] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

variable {U : Subgroup G} [U.Normal] (r : G ⧸ U → G)
  (hr : ∀ q, (r q : G ⧸ U) = q) (hk : ∀ q, r q ∈ R.maximalCompact)
  (ha : ∀ q, R.conjSubalgebra (r q) t = t)
  (hU : Subgroup.connectedComponentOfOne G ≤ U)
  (hu : ∀ g ∈ U, ∃ m ∈ Subgroup.connectedComponentOfOne G, ∀ x : t, R.adjoint g x = R.adjoint m x)
  (hc : ∀ g : G, (∀ x : t, R.adjoint g x = x) → g ∈ U)
local notation "A" => (fun q => LieEquiv.symm (R.cartanConjLieEquiv (ha q)))

/-- An inverse component representative followed by an inverse compact Weyl action. -/
def componentCompactAction (p : (G ⧸ U) × J) : t →ₗ[ℝ] t :=
  (discreteSeriesWeylInverse ht p.2).toLinearEquiv.toLinearMap.comp
    ((A) p.1).toLinearEquiv.toLinearMap

omit [U.Normal] in
theorem coe_componentCompactAction (p : (G ⧸ U) × J) (x : t) :
    (componentCompactAction ht r ha p x : R.lieAlgebra) =
      R.adjoint ((p.2.out : G)⁻¹ * (r p.1)⁻¹) x := by
  change (discreteSeriesWeylInverse ht p.2 ((A) p.1 x) : R.lieAlgebra) = _
  dsimp only
  rw [discreteSeriesWeylInverse, R.coe_cartanConjLieEquiv_symm,
    R.coe_cartanConjLieEquiv_symm, map_mul, LinearEquiv.mul_apply]

include hr hU hc in
set_option maxHeartbeats 1200000 in
theorem componentCompactAction_injective : Function.Injective (componentCompactAction ht r ha) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ e
  let f (a : G ⧸ U) (w : J) := (w.out : G)⁻¹ * (r a)⁻¹
  have hfix (x : t) : R.adjoint ((f p i)⁻¹ * f q j) x = x := by
    have hex := congrArg (fun d : t →ₗ[ℝ] t => (d x : R.lieAlgebra)) e
    rw [coe_componentCompactAction, coe_componentCompactAction] at hex
    change R.adjoint (f p i) x = R.adjoint (f q j) x at hex
    rw [map_mul, LinearEquiv.mul_apply, ← hex, R.adjoint_inv_adjoint]
  have hq : (f p i : G ⧸ U) = (f q j : G ⧸ U) := QuotientGroup.eq.mpr (hc _ hfix)
  have hval (a : G ⧸ U) (w : J) : (f a w : G ⧸ U) = a⁻¹ := by
    unfold f
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv, hr, (show ((w.out : G) : G ⧸ U) = 1 from (QuotientGroup.eq_one_iff _).mpr (hU w.out.property.1)),
      inv_one, one_mul]
  rw [hval, hval] at hq
  obtain rfl := inv_injective hq
  congr 1
  apply discreteSeriesWeylInverse_injective ht
  apply LieEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := ((A) p).surjective x
  exact congrArg (fun d : t →ₗ[ℝ] t => d y) e

omit [U.Normal] in
include hr hk hu in
set_option maxHeartbeats 1600000 in
theorem range_componentCompactAction : Set.range (componentCompactAction ht r ha) =
    {d | R.IsFullCompactCartanAction t d} := by
  ext d
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_, R.maximalCompact.mul_mem (R.maximalCompact.inv_mem
      (R.mem_maximalCompact_of_compactCartan_normalizer ht p.2.out.property))
      (R.maximalCompact.inv_mem (hk p.1)), fun x => (coe_componentCompactAction ht r ha p x).symm⟩
  rintro ⟨g,_,hg⟩
  let q := ((g⁻¹ : G) : G ⧸ U)
  have hgr : g * r q ∈ U := by
    have e : ((g⁻¹ : G) : G ⧸ U) = (r q : G ⧸ U) := (hr q).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp e
  obtain ⟨m,hm,hem⟩ := hu _ hgr
  have hmt (X : R.lieAlgebra) (hX : X ∈ t.toSubmodule) : R.adjoint m X ∈ t.toSubmodule := by
    rw [← hem ⟨X,hX⟩, map_mul, LinearEquiv.mul_apply,
      ← R.coe_cartanConjLieEquiv (ha q) ⟨X,hX⟩, hg]
    exact Subtype.property _
  have he := conjSubalgebra_eq_of_mapsTo hmt
  let n : N := ⟨m, hm, Subgroup.mem_normalizer_iff.mpr fun a =>
    (R.mem_compactCartanSubgroup_conj_iff he a).symm⟩
  refine ⟨(q, QuotientGroup.mk n⁻¹), LinearMap.ext fun x => Subtype.ext ?_⟩
  change (discreteSeriesWeylInverse ht (QuotientGroup.mk n⁻¹) ((A) q x) : R.lieAlgebra) = _
  rw [coe_discreteSeriesWeylInverse_mk, Subgroup.coe_inv, inv_inv]
  change R.adjoint m ((A) q x : R.lieAlgebra) = _
  rw [← hem, map_mul, LinearEquiv.mul_apply]
  dsimp only
  rw [R.coe_cartanConjLieEquiv_symm, R.adjoint_adjoint_inv, hg]

include hr hk hU hu hc in
theorem fullCompactCharacterSum_eq_sum [Finite (G ⧸ U)] (S : Finset (t →ₗ[ℝ] ℂ))
    (lam : t →ₗ[ℝ] ℂ) (x : t) : R.fullCompactCharacterSum t S lam x =
      ∑ᶠ q, compactCharacterWeylSum ht S lam ((A) q x) := by
  let : Finite J := R.finite_compactWeylGroup (compactCartanExponential R) ht
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (G ⧸ U)
  have hinj := componentCompactAction_injective ht r hr ha hU hc
  have er := range_componentCompactAction ht r hr hk ha hu
  have es : (↑(Finset.univ.image (componentCompactAction ht r ha)) : Set (t →ₗ[ℝ] t)) =
      {d | R.IsFullCompactCartanAction t d} := by rw [Finset.coe_image, Finset.coe_univ, image_univ, er]
  rw [fullCompactCharacterSum, ← es, finsum_mem_coe_finset, Finset.sum_image hinj.injOn,
    Fintype.sum_prod_type, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [compactCharacterWeylSum, finsum_eq_sum_of_fintype]
  rfl

end RealReductiveGroup
end Langlands.RealReductive
