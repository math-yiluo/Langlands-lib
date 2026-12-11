import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.CompactCartanCasimirValue
import Langlands.Representation.RealReductive.CompactCartanRootCharacterDifferential
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # The compact Cartan subgroup and its Weyl group in a connected group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup 𝔸 G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem mem_identity (g : G) : g ∈ Subgroup.connectedComponentOfOne G := by
  rw [connectedComponentOfOne_eq_top]
  exact Subgroup.mem_top _

/-- In a connected group the compact Cartan subgroup is the Cartan subgroup of the zero group. -/
def connectedCompactCartanEquiv (h𝔱 : R.IsCompactCartan 𝔱) :
    R.compactCartanSubgroup 𝔱 ≃ₜ* R.cartanSubgroup 𝔱 where
  toFun := R.compactCartanToCartan h𝔱
  invFun b := ⟨(b : R.zeroGroup), R.mem_compactCartanSubgroup.mpr
    ⟨mem_identity _, R.mem_cartanSubgroup.mp b.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := R.continuous_compactCartanToCartan h𝔱
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [ConnectedSpace G] in
private theorem cartanSubgroup_mem_maximalCompact (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.cartanSubgroup 𝔱) : ((b : R.zeroGroup) : G) ∈ R.maximalCompact := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔱.isThetaStableCartan
  obtain ⟨⟨t, X⟩, rfl⟩ := e.surjective b
  have hX : (X : R.lieAlgebra) = 0 :=
    (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _
      (h𝔱.2 X.2.1) X.2.2.1
  rw [he, hX, R.exp_zero, mul_one]
  exact t.2.2

private theorem exists_exp_eq_of_mem_compactCartan (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.compactCartanSubgroup 𝔱) : ∃ X : 𝔱, R.exp (X : R.lieAlgebra) = (b : G) := by
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  let e := R.fullSliceEquiv h₀
  have hconn : ConnectedSpace R.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  let b₀ := R.connectedCompactCartanEquiv h𝔱 b
  obtain ⟨Y, hY⟩ := ellipticCartanSubgroupExp R hconn 𝔱 h𝔱.isEllipticCartan
    (b₀ : R.zeroGroup) b₀.property
  refine ⟨R.cartanZeroToCartan 𝔱 Y, ?_⟩
  rw [← R.coe_cartanZeroExp, hY]
  rfl

/-- A compact Cartan in a connected real reductive group has finite Weyl group. -/
theorem finite_compactWeylGroup_of_isCompactCartan (h𝔱 : R.IsCompactCartan 𝔱) :
    Finite (R.compactWeylGroup 𝔱) := by
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  let N₀ := Subgroup.normalizer (R.cartanSubgroup 𝔱 : Set R.zeroGroup)
  let e := R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)
  have hB (g : R.zeroGroup) : g ∈ R.cartanSubgroup 𝔱 ↔ e g ∈ R.compactCartanSubgroup 𝔱 :=
    ⟨fun hg => R.mem_compactCartanSubgroup.mpr ⟨mem_identity _, R.mem_cartanSubgroup.mp hg⟩,
      fun hg => R.mem_cartanSubgroup.mpr (R.mem_compactCartanSubgroup.mp hg).2⟩
  have hN (g : R.zeroGroup) : g ∈ N₀ ↔ e g ∈ N := by
    change g ∈ Subgroup.normalizer _ ↔ e g ∈ Subgroup.connectedComponentOfOne G ⊓ _
    rw [Subgroup.mem_inf, and_iff_right (mem_identity (e g))]
    simp only [Subgroup.mem_normalizer_iff]
    constructor
    · intro hg x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← map_inv, ← map_mul, ← map_mul, ← hB, ← hB]
      exact hg y
    · intro hg x
      simpa only [hB, map_mul, map_inv] using hg (e x)
  let φ : N₀ →* N :=
    (e.toMonoidHom.comp N₀.subtype).codRestrict N (fun n => (hN n.val).mp n.property)
  have hφ : Function.Surjective φ := by
    intro n
    refine ⟨⟨e.symm n.val, (hN _).mpr (by simpa only [e.apply_symm_apply] using n.property)⟩, ?_⟩
    exact Subtype.ext (e.apply_symm_apply _)
  let B₀ := (R.cartanSubgroup 𝔱).subgroupOf N₀
  let K := (weylConjugation (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)).ker
  have hK : B₀ ≤ K.comap φ := by
    intro n hn
    rw [Subgroup.mem_comap, show K = _ from weylConjugation_ker _ _, Subgroup.mem_subgroupOf]
    refine ⟨mem_identity _, ?_⟩
    change e n.val ∈ Subgroup.centralizer (R.compactCartanSubgroup 𝔱 : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    obtain ⟨X, hX⟩ := R.exists_exp_eq_of_mem_compactCartan h𝔱 ⟨b, hb⟩
    have hfix := R.mem_cartanSubgroup.mp hn X X.property
    have hconj := R.exp_adjoint_eq (e n.val) (X : R.lieAlgebra)
    change R.adjoint (e n.val) (X : R.lieAlgebra) = X at hfix
    rw [hfix, hX] at hconj
    calc
      b * e n.val = (e n.val * b * (e n.val)⁻¹) * e n.val :=
        congrArg (· * e n.val) hconj
      _ = _ := by group
  have := R.finite_cartanWeylGroup_of_thetaStable R.isInnerType_of_connectedSpace
    h𝔱.isThetaStableCartan
  exact Finite.of_surjective (QuotientGroup.map B₀ K φ hK)
    (QuotientGroup.map_surjective_of_surjective B₀ K φ
      (QuotientGroup.mk_surjective.comp hφ) hK)

/-- The differential of a continuous compact Cartan character is imaginary valued. -/
theorem IsCharacterDifferential.re_eq_zero_of_continuous (h𝔱 : R.IsCompactCartan 𝔱)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} (hc : Continuous ξ) {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hν : R.IsCharacterDifferential 𝔱 ξ ν) (X : 𝔱) : (ν X).re = 0 := by
  let B := R.compactCartanSubgroup 𝔱
  have : CompactSpace B := R.compactSpace_compactCartanSubgroup h𝔱
  let f (b : B) := ‖(ξ b : ℂ)‖
  have hf : Continuous f := (Units.continuous_val.comp hc).norm
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty (α := B)) hf.continuousOn
  have hle (b' : B) : f b' ≤ f b := hb (Set.mem_univ b')
  have hmul (a b : B) : f (a * b) = f a * f b := by simp [f]
  have hone : f 1 = 1 := by simp [f]
  have hb₁ : f b ≤ 1 := by
    have hbb := hle (b * b)
    rw [hmul] at hbb
    have hpos : 0 < f b := norm_pos_iff.mpr (ξ b).ne_zero
    nlinarith
  let x : B := ⟨R.exp (X : R.lieAlgebra), (compactCartanCharacterData R 𝔱 h𝔱).1 X⟩
  have hx₁ := (hle x).trans hb₁
  have hx₂ := (hle x⁻¹).trans hb₁
  have hx : f x = 1 := by
    have hprod := hmul x x⁻¹
    rw [mul_inv_cancel, hone] at hprod
    have hnonneg : 0 ≤ f x := norm_nonneg _
    nlinarith
  change ‖(ξ x : ℂ)‖ = 1 at hx
  rw [hν X x rfl, Complex.norm_exp, Real.exp_eq_one_iff] at hx
  exact hx

/-- Harish-Chandra parameters for the compact Cartan are imaginary valued. -/
theorem IsHarishChandraParameter.re_eq_zero (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (h : R.IsHarishChandraParameter 𝔱 lam) (X : 𝔱) : (lam X).re = 0 := by
  obtain ⟨Δ, hΔ, -, ξ, hc, hξ⟩ := h
  have hX := IsCharacterDifferential.re_eq_zero_of_continuous R h𝔱 hc hξ X
  simpa only [LinearMap.sub_apply, Complex.sub_re, R.rho_re_eq_zero h𝔱 hΔ, sub_zero] using hX

end Langlands.RealReductive.RealReductiveGroup
