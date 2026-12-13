import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitStatement
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCartanCharacterNonvanishingProof
import Langlands.Representation.RealReductive.CompactCartanTensorExpansion
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof
import Langlands.Representation.RealReductive.SchmidCompactCartanCancellation

/-! # The Weyl orbit determined by the compact Cartan character formula -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace Langlands.RealReductive

open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

open private compactCartan_root_eigenvalue_eq_exp compactCartan_root_exp_ne_one from
  Langlands.Representation.RealReductive.SchmidCompactCartanCancellation
open private det_adjoint_pos_of_weylAct_eq exists_regular_separating_direction
  mem_cartanRegularElements_of_isRegularElement from
  Langlands.Representation.RealReductive.CompactCartanCharacterNonvanishingProof

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

namespace FormulaOrbit

local notation "B" => R.compactCartanSubgroup 𝔱
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) B
local notation "W" => R.compactWeylGroup 𝔱
local notation "q" => (Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2

variable (h𝔱 : R.IsCompactCartan 𝔱) {lam ν : 𝔱 →ₗ[ℝ] ℂ}

include h𝔱 in
private theorem pres (n : N) : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule :=
  (compactCartanCharacterData R 𝔱 h𝔱).2.1 _ n.property

private def act (n : N) (μ : 𝔱 →ₗ[ℝ] ℂ) := R.weylAct 𝔱 (n : G) (pres h𝔱 n⁻¹) μ

private def det (n : N) : ℂ :=
  ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict (pres h𝔱 n)) : ℝ) : ℂ)

private def roots (hl : R.IsRegularParameter 𝔱 lam) :=
  R.positiveRootsFinset h𝔱 ((compactCartanCharacterData R 𝔱 h𝔱).2.2.2.1 lam hl)

private theorem coe_roots (hl : R.IsRegularParameter 𝔱 lam) :
    (roots h𝔱 hl : Set (𝔱 →ₗ[ℝ] ℂ)) = R.positiveRootsOfForm 𝔱 lam := by
  ext α
  simp [roots]

private theorem positive (hl : R.IsRegularParameter 𝔱 lam) :
    R.IsCartanPositiveSystem 𝔱 (roots h𝔱 hl) := by
  obtain ⟨X, hX, he⟩ := (compactCartanCharacterData R 𝔱 h𝔱).2.2.2.1 lam hl
  have e : roots h𝔱 hl = R.compactCartanPositiveFinset h𝔱 X := by
    apply Finset.coe_injective
    rw [coe_roots, he, R.coe_compactCartanPositiveFinset]
  rw [e]
  exact R.isCartanPositiveSystem_compactCartanPositiveFinset h𝔱 hX

private def denom (P : Finset (𝔱 →ₗ[ℝ] ℂ)) (X : 𝔱) :=
  ∏ α ∈ P, (Complex.exp (α X / 2) - Complex.exp (-(α X / 2)))

private theorem denom_eq (P : Finset (𝔱 →ₗ[ℝ] ℂ)) (X : 𝔱) :
    denom P X = (∏ α ∈ P, (1 - Complex.exp (-α X))) * Complex.exp (rho (P : Set _) X) := by
  have hr : rho (P : Set _) X = ∑ α ∈ P, α X / 2 := by
    rw [rho, finsum_mem_coe_finset, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
      ← Finset.sum_div]
    ring
  rw [hr, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [sub_mul, one_mul, ← Complex.exp_add, show -α X + α X / 2 = -(α X / 2) by ring]

open Classical in
private theorem denom_sign {P Q : Finset (𝔱 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔱 P)
    (hQ : R.IsCartanPositiveSystem 𝔱 Q) (X : 𝔱) :
    denom Q X = (-1 : ℂ) ^ (Q \ P).card * denom P X := by
  let f (α : 𝔱 →ₗ[ℝ] ℂ) := Complex.exp (α X / 2) - Complex.exp (-(α X / 2))
  have he : (∏ α ∈ Q \ P, f α) = (-1 : ℂ) ^ (Q \ P).card * ∏ α ∈ P \ Q, f α := by
    have hs : (∏ α ∈ P \ Q, f α) = ∏ α ∈ Q \ P, f (-α) := by
      refine Finset.prod_nbij' (fun α => -α) (fun α => -α) ?_ ?_ (fun _ _ => neg_neg _)
        (fun _ _ => neg_neg _) (fun _ _ => by simp)
      · intro α hα
        simp only [Finset.mem_sdiff] at hα ⊢
        exact ⟨(hQ.neg_mem_iff (hP.isCartanRoot hα.1)).2 hα.2, hP.2.1 α hα.1⟩
      · intro α hα
        simp only [Finset.mem_sdiff] at hα ⊢
        exact ⟨(hP.neg_mem_iff (hQ.isCartanRoot hα.1)).2 hα.2, hQ.2.1 α hα.1⟩
    rw [hs, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ => by simp [f, neg_div]
  change (∏ α ∈ Q, f α) = _ * (∏ α ∈ P, f α)
  rw [← Finset.prod_inter_mul_prod_sdiff Q P, ← Finset.prod_inter_mul_prod_sdiff P Q,
    Finset.inter_comm Q P, he, mul_left_comm]

set_option maxHeartbeats 600000 in
private theorem formula [Fintype W] (hl : R.IsRegularParameter 𝔱 lam) {Θ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ) (rep : W → N)
    (hr : ∀ w, QuotientGroup.mk (rep w) = w) (g : R.zeroGroup) (hg : (g : G) ∈ B)
    (hreg : R.IsRegular (g : G)) (X : 𝔱) (hX : (g : G) = R.exp X) :
    Θ g * denom (roots h𝔱 hl) X = (-1 : ℂ) ^ q *
      ∑ w : W, det h𝔱 (rep w) * Complex.exp (act h𝔱 (rep w) lam X) := by
  obtain ⟨ξ, d, ζ, _, hd, hz, hf⟩ := hΘ
  let b : B := ⟨g, hg⟩
  let P := roots h𝔱 hl
  have hζ (α : 𝔱 →ₗ[ℝ] ℂ) (ha : α ∈ P) : (ζ α b : ℂ) = Complex.exp (-α X) := by
    have hm : α ∈ R.positiveRootsOfForm 𝔱 lam := (coe_roots h𝔱 hl) ▸
      (show α ∈ (roots h𝔱 hl : Set _) from ha)
    apply compactCartan_root_eigenvalue_eq_exp R 𝔱 (compactCartanRootNegation R 𝔱 h𝔱 α hm.1).2 X
    rw [← hX]
    exact hz α hm b
  have h := hf g hg hreg
  rw [← coe_roots h𝔱 hl, finprod_mem_coe_finset, finsum_eq_sum_of_fintype,
    Finset.prod_congr rfl (fun α ha => congrArg (1 - ·) (hζ α ha))] at h
  rw [denom_eq, ← mul_assoc, h, mul_assoc, Finset.sum_mul, coe_roots]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨hξ, hdw⟩ := hd (rep w) (pres h𝔱 _) (pres h𝔱 (rep w)⁻¹)
  rw [hr w] at hdw hξ
  rw [hdw, hξ X b hX, mul_assoc, ← Complex.exp_add, LinearMap.sub_apply, sub_add_cancel]
  rfl

private theorem denom_ne_zero (hl : R.IsRegularParameter 𝔱 lam) (b : B)
    (hb : R.IsRegular (b : G)) (X : 𝔱) (hX : (b : G) = R.exp X) :
    denom (roots h𝔱 hl) X ≠ 0 := by
  rw [denom_eq]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun α ha => ?_) (Complex.exp_ne_zero _)
  have hα := (positive h𝔱 hl).isCartanRoot ha
  exact sub_ne_zero.mpr (compactCartan_root_exp_ne_one R 𝔱 h𝔱
    (compactCartanRootNegation R 𝔱 h𝔱 α hα).2 b hb X hX).symm

private theorem act_mul (m n : N) (μ : 𝔱 →ₗ[ℝ] ℂ) :
    act h𝔱 (m * n) μ = act h𝔱 m (act h𝔱 n μ) := by
  ext X
  simp only [act, weylAct_apply]
  apply congrArg μ
  apply Subtype.ext
  change R.adjoint ((m : G) * (n : G))⁻¹ X = R.adjoint (n : G)⁻¹ (R.adjoint (m : G)⁻¹ X)
  rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]

private theorem det_mul (m n : N) : det h𝔱 (m * n) = det h𝔱 m * det h𝔱 n := by
  let L (a : N) := (R.adjoint (a : G)).toLinearMap.restrict (pres h𝔱 a)
  have he : L (m * n) = (L m).comp (L n) := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change R.adjoint ((m : G) * (n : G)) X = R.adjoint (m : G) (R.adjoint (n : G) X)
    rw [map_mul, LinearEquiv.mul_apply]
  change ((LinearMap.det (L (m * n)) : ℝ) : ℂ) = _
  rw [he, LinearMap.det_comp, Complex.ofReal_mul]
  rfl

open Classical in
private theorem det_sign (hl : R.IsRegularParameter 𝔱 lam) (hv : R.IsRegularParameter 𝔱 ν)
    (n : N) (hn : ν = act h𝔱 n lam) :
    det h𝔱 n = (-1 : ℂ) ^ (roots h𝔱 hv \ roots h𝔱 hl).card := by
  let ι : Subgroup.connectedComponentOfOne G → R.zeroGroup :=
    Subgroup.inclusion (R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan h𝔱)
  have hc : Continuous ι := continuous_subtype_val.subtype_mk _
  let a : Subgroup.connectedComponentOfOne G := ⟨n, n.property.1⟩
  have ha : ι a ∈ Subgroup.connectedComponentOfOne R.zeroGroup := by
    let : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
      isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact hc.mapsTo_connectedComponent 1 (show a ∈ connectedComponent 1 by simp)
  have hg := conjSubalgebra_eq_of_mapsTo (pres h𝔱 n)
  have ht : R.cartanRootTransport hg = ⇑(R.cartanConjForms hg) := by
    funext α
    exact weylAct_eq_cartanConjForms (pres h𝔱 n⁻¹) hg α
  have he : roots h𝔱 hv = (roots h𝔱 hl).image (R.cartanRootTransport hg) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, ht, coe_roots, coe_roots, hn, act,
      weylAct_eq_cartanConjForms _ hg, R.positiveRootsOfForm_cartanConjForms hg h𝔱.2]
  rw [he]
  exact R.det_adjoint_restrict_eq_neg_one_pow_of_mem_connectedComponentOfOne
    h𝔱.isThetaStableCartan (positive h𝔱 hl) (ι a) ha (pres h𝔱 n)

set_option maxHeartbeats 600000 in
include h𝔱 in
private theorem eq_of_conjugate [Fintype W] (hl : R.IsRegularParameter 𝔱 lam)
    (hv : R.IsRegularParameter 𝔱 ν) {Θ Ψ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (hΨ : R.IsDiscreteSeriesCharacterFormula 𝔱 ν Ψ) (hc : R.IsWeylConjugate 𝔱 lam ν)
    (g : R.zeroGroup) (hg : (g : G) ∈ B) (hreg : R.IsRegular (g : G)) : Θ g = Ψ g := by
  classical
  obtain ⟨a, ha, _, hn⟩ := hc
  let n : N := ⟨a, ha⟩
  let u : W := QuotientGroup.mk n
  let rep (w : W) : N := Quotient.out w
  have hr (w : W) : QuotientGroup.mk (rep w) = w := QuotientGroup.out_eq' w
  let rep' (w : W) := rep (w * u⁻¹) * n
  have hr' (w : W) : QuotientGroup.mk (rep' w) = w := by
    change (QuotientGroup.mk (rep (w * u⁻¹)) : W) * u = w
    rw [hr, inv_mul_cancel_right]
  obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 h𝔱 ⟨g, hg⟩
  have h₁ := formula h𝔱 hl hΘ rep' hr' g hg hreg X hX.symm
  have h₂ := formula h𝔱 hv hΨ rep hr g hg hreg X hX.symm
  have hs := det_sign h𝔱 hl hv n hn
  have hD := denom_sign (positive h𝔱 hl) (positive h𝔱 hv) X
  rw [← hs] at hD
  apply mul_right_cancel₀ (denom_ne_zero h𝔱 hv ⟨g, hg⟩ hreg X hX.symm)
  rw [h₂, hD, mul_left_comm, h₁, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight u⁻¹) _ _ fun w => ?_
  change det h𝔱 n * (det h𝔱 (rep (w * u⁻¹) * n) * Complex.exp (act h𝔱 (rep (w * u⁻¹) * n) lam X)) =
    det h𝔱 (rep (w * u⁻¹)) * Complex.exp (act h𝔱 (rep (w * u⁻¹)) ν X)
  have hsq : det h𝔱 n * det h𝔱 n = 1 := by
    rw [hs, ← sq, pow_right_comm, neg_sq, one_pow, one_pow]
  rw [act_mul, ← show ν = act h𝔱 n lam from hn, det_mul, ← mul_assoc, mul_left_comm, hsq, mul_one]

set_option maxHeartbeats 800000 in
include h𝔱 in
private theorem conjugate_of_eq [Fintype W] (hl : R.IsRegularParameter 𝔱 lam)
    (hv : R.IsRegularParameter 𝔱 ν) {Θ Ψ : R.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (hΨ : R.IsDiscreteSeriesCharacterFormula 𝔱 ν Ψ)
    (he : ∀ g : R.zeroGroup, (g : G) ∈ B → R.IsRegular (g : G) → Θ g = Ψ g) :
    R.IsWeylConjugate 𝔱 lam ν := by
  classical
  let rep (w : W) : N := if w = 1 then 1 else Quotient.out w
  have hr (w : W) : QuotientGroup.mk (rep w) = w := by
    by_cases hw : w = 1
    · simp [rep, hw]
    · simpa only [rep, ite_eq_right hw] using QuotientGroup.out_eq' w
  let s := (-1 : ℂ) ^ (roots h𝔱 hv \ roots h𝔱 hl).card
  let a : W ⊕ W → 𝔱 →ₗ[ℝ] ℂ := Sum.elim (fun w => act h𝔱 (rep w) ν) (fun w => act h𝔱 (rep w) lam)
  let c : W ⊕ W → ℂ := Sum.elim (fun w => det h𝔱 (rep w)) (fun w => -s * det h𝔱 (rep w))
  have h₁ : a (.inl 1) = ν := by
    ext Y
    simp [a, act, rep, weylAct_apply]
  obtain ⟨X, hX, hsep⟩ := exists_regular_separating_direction R h𝔱 a
  have hsum : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ∑ i, c i * Complex.exp ((t : ℂ) * a i X) = 0 := by
    filter_upwards [(cartanRegularExponential R).2 𝔱 h𝔱.1 (X : R.lieAlgebra)
      (mem_cartanRegularElements_of_isRegularElement R h𝔱.1 hX)] with t ht
    let Y : 𝔱 := t • X
    let g : R.zeroGroup := ⟨R.exp (Y : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp
      (R.realKAlgebra_le_lieZeroGroup (h𝔱.2 Y.property))⟩
    have hg : (g : G) ∈ B := (compactCartanCharacterData R 𝔱 h𝔱).1 Y
    have hl' := formula h𝔱 hl hΘ rep hr g hg ht Y rfl
    have hv' := formula h𝔱 hv hΨ rep hr g hg ht Y rfl
    rw [← he g hg ht, denom_sign (positive h𝔱 hl) (positive h𝔱 hv), mul_left_comm, hl',
      mul_left_comm] at hv'
    have hf := mul_left_cancel₀ (show (-1 : ℂ) ^ q ≠ 0 by simp) hv'
    simp only [Y, map_smul, Complex.real_smul] at hf
    simp only [Fintype.sum_sum_type, a, c, Sum.elim_inl, Sum.elim_inr, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul, ← sub_eq_add_neg]
    exact sub_eq_zero.mpr hf.symm
  by_contra hn
  let S := Finset.univ.filter fun i => a i X = ν X
  have hz : ∑ i ∈ S, c i = 0 :=
    Langlands.sum_filter_eq_zero_of_eventually_exp_sum_eq_zero (fun i => a i X) c hsum (ν X)
  have hp : 0 < ∑ i ∈ S, (c i).re := by
    apply Finset.sum_pos
    · intro i hi
      have hei : a i = ν := (hsep i (.inl 1) (by rw [h₁]; exact (Finset.mem_filter.mp hi).2)).trans h₁
      cases i with
      | inl w =>
        change 0 < (det h𝔱 (rep w)).re
        rw [det, Complex.ofReal_re]
        exact det_adjoint_pos_of_weylAct_eq R h𝔱 hv (rep w) (pres h𝔱 _) (pres h𝔱 (rep w)⁻¹) hei
      | inr w => exact (hn ⟨rep w, (rep w).property, pres h𝔱 (rep w)⁻¹, hei.symm⟩).elim
    · exact ⟨.inl 1, by simp [S, h₁]⟩
  have hrz := congrArg Complex.re hz
  rw [Complex.re_sum, Complex.zero_re] at hrz
  exact hp.ne' hrz

end FormulaOrbit

/-- The compact Cartan formula distinguishes precisely the compact Weyl orbits. -/
theorem compactCartanFormulaOrbit (R : RealReductiveGroup A G) :
    CompactCartanFormulaOrbitStatement R := by
  intro 𝔱 h𝔱 lam _ hl ν _ hv Θ Ψ hΘ hΨ
  let : Finite (R.compactWeylGroup 𝔱) := R.finite_compactWeylGroup (compactCartanExponential R) h𝔱
  let : Fintype (R.compactWeylGroup 𝔱) := Fintype.ofFinite _
  exact ⟨FormulaOrbit.conjugate_of_eq h𝔱 hl hv hΘ hΨ,
    FormulaOrbit.eq_of_conjugate h𝔱 hl hv hΘ hΨ⟩

end Langlands.RealReductive
