import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Representation.RealReductive.CartanGenericCentralizer
import Langlands.Representation.RealReductive.CartanLeviClassGeometry
import Langlands.Representation.RealReductive.InducedCartanCharacterStatement

/-! # Weyl representatives for the induced character on the attaching Cartan -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure Set
open scoped Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (H : Set R.zeroGroup)

variable (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

/-- View the conjugate of a point of the attaching Cartan by a normalizer element
as an element of the Levi subgroup. -/
def cartanLeviConjugate (n : N) (h : H) : P.leviSubgroup :=
  let t := R.cartanConj 𝔥 n⁻¹ h
  ⟨(t : G), RealReductiveGroup.cartanSubgroup_mem_leviSubgroup hSplit t⟩

theorem coe_cartanLeviConjugate (n : N) (h : H) :
    (P.cartanLeviConjugate hSplit n h : G) = (n : G) * (h : G) * (n : G)⁻¹ := by
  simp only [cartanLeviConjugate, RealReductiveGroup.coe_cartanConj, Subgroup.coe_mul,
    Subgroup.coe_inv, inv_inv]

private theorem zeroProjection_mem_levi (hI : R.IsInnerType) (m : P.leviSubgroup) :
    (R.zeroProjection hI m : G) ∈ P.leviSubgroup := by
  let a := R.splitProjection hI (m : G)
  have ha : (a : G) ∈ P.leviSubgroup := by
    intro X hX
    let Y : R.lieAlgebra := ⟨X, P.splitPart_le hX⟩
    have hFix : R.adjoint (a : G) Y = Y := by
      rw [R.adjoint_eq_one_of_splitComponent a.property]
      rfl
    simpa only [R.coe_adjoint_apply, ← R.ad_apply] using
      congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hFix
  have he : (R.zeroProjection hI m : G) = (m : G) * (a : G)⁻¹ := by
    calc
      _ = ((R.zeroProjection hI m : G) * (a : G)) * (a : G)⁻¹ := by group
      _ = _ := congrArg (fun x : G => x * (a : G)⁻¹)
        (R.zeroProjection_mul_splitProjection hI (m : G))
  rw [he]
  exact P.leviSubgroup.mul_mem m.property (P.leviSubgroup.inv_mem ha)

private theorem conj_zeroProjection (hI : R.IsInnerType) (m : G) (x : R.zeroGroup) :
    ((R.zeroProjection hI m * x * (R.zeroProjection hI m)⁻¹ : R.zeroGroup) : G) =
      m * (x : G) * m⁻¹ := by
  let z := (R.zeroProjection hI m : G)
  let a := R.splitProjection hI m
  have hm : z * (a : G) = m := R.zeroProjection_mul_splitProjection hI m
  change z * (x : G) * z⁻¹ = m * (x : G) * m⁻¹
  rw [← hm, mul_inv_rev, mul_assoc z (a : G) (x : G), R.splitComponent_commute hI a (x : G)]
  group

private theorem mul_inv_mem_levi_of_conj (hI : R.IsInnerType) (h : H)
    (hCentral : Subgroup.centralizer {(h : R.zeroGroup)} ≤ H)
    (n₁ n₂ : N) (m : P.leviSubgroup)
    (he : (P.cartanLeviConjugate hSplit n₂ h : G) =
      (m : G) * (P.cartanLeviConjugate hSplit n₁ h : G) * (m : G)⁻¹) :
    (n₂ : G) * (n₁ : G)⁻¹ ∈ P.leviSubgroup := by
  let z := R.zeroProjection hI (m : G)
  let a := (n₂ : R.zeroGroup)⁻¹ * z * (n₁ : R.zeroGroup)
  have hz : (z : G) ∈ P.leviSubgroup := P.zeroProjection_mem_levi hI m
  have hEq : (n₂ : R.zeroGroup) * (h : R.zeroGroup) * (n₂ : R.zeroGroup)⁻¹ =
      z * ((n₁ : R.zeroGroup) * (h : R.zeroGroup) * (n₁ : R.zeroGroup)⁻¹) * z⁻¹ := by
    apply Subtype.ext
    rw [conj_zeroProjection hI (m : G)]
    simpa only [P.coe_cartanLeviConjugate hSplit, Subgroup.coe_mul, Subgroup.coe_inv] using he
  have ha : a * (h : R.zeroGroup) * a⁻¹ = h := by
    dsimp only [a]
    calc
      _ = (n₂ : R.zeroGroup)⁻¹ *
          (z * ((n₁ : R.zeroGroup) * (h : R.zeroGroup) * (n₁ : R.zeroGroup)⁻¹) * z⁻¹) *
          (n₂ : R.zeroGroup) := by group
      _ = _ := by rw [← hEq]; group
  have haH : a ∈ H := hCentral (Subgroup.mem_centralizer_singleton_iff.mpr
    (mul_inv_eq_iff_eq_mul.mp ha))
  let t := R.cartanConj 𝔥 n₁⁻¹ ⟨a⁻¹, (H).inv_mem haH⟩
  have ht := RealReductiveGroup.cartanSubgroup_mem_leviSubgroup hSplit t
  have hn : (n₂ : G) * (n₁ : G)⁻¹ = (z : G) * (t : G) := by
    simp only [t, RealReductiveGroup.coe_cartanConj, a, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    group
  rw [hn]
  exact P.leviSubgroup.mul_mem hz ht

open Classical in
/-- A fixed finite set of normalizer elements gives the Levi-class representatives
of almost every regular point of the attaching Cartan, with distinct representatives
giving distinct elements of the Levi. -/
theorem exists_ae_isLeviClassRepresentatives_cartanLeviConjugate
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (μH : Measure H) [μH.IsHaarMeasure] :
    ∃ S : Finset N, S.Nonempty ∧
      ∀ᵐ h : H ∂μH, R.IsRegular (h : G) →
        P.IsLeviClassRepresentatives (h : R.zeroGroup) (S.image (fun n =>
          P.cartanLeviConjugate hSplit n h)) ∧
        Set.InjOn (fun n => P.cartanLeviConjugate hSplit n h) (S : Set N) := by
  classical
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  let L : Subgroup N := P.leviSubgroup.comap (R.zeroGroup.subtype.comp (N).subtype)
  have hHL : (H).subgroupOf N ≤ L :=
    fun n hn => RealReductiveGroup.cartanSubgroup_mem_leviSubgroup hSplit ⟨n, hn⟩
  let W := R.cartanWeylGroup 𝔥
  let Q := LeftQuotient L
  let : Finite W := R.finite_cartanWeylGroup_of_innerType hI h𝔥.1
  let : Finite (LeftQuotient ((H).subgroupOf N)) :=
    Finite.of_equiv W (QuotientGroup.quotientRightRelEquivQuotientLeftRel ((H).subgroupOf N)).symm
  let : Finite Q := Finite.of_surjective (leftQuotientProjection hHL) (by
    intro q
    obtain ⟨n, rfl⟩ := Quotient.exists_rep q
    exact ⟨leftQuotientMap ((H).subgroupOf N) n, rfl⟩)
  let := Fintype.ofFinite Q
  let r (q : Q) : N := Quotient.out q
  have hr (q : Q) : leftQuotientMap L (r q) = q := Quotient.out_eq q
  let S := Finset.univ.image r
  have hIn (q : Q) : r q ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  have hDistinct (n₁ n₂ : N) (h₁ : n₁ ∈ S) (h₂ : n₂ ∈ S)
      (h : (n₂ : G) * (n₁ : G)⁻¹ ∈ P.leviSubgroup) : n₂ = n₁ := by
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp h₂
    have he : leftQuotientMap L (r q₁) = leftQuotientMap L (r q₂) :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr h)
    rw [hr, hr] at he
    exact congrArg r he.symm
  refine ⟨S, ⟨r (leftQuotientMap L 1), hIn _⟩, ?_⟩
  filter_upwards [R.ae_centralizer_le_cartanSubgroup hR h𝔥.1 μH] with h hc hReg
  let x (n : N) := P.cartanLeviConjugate hSplit n h
  have hEq (n₁ n₂ : N) (hn₁ : n₁ ∈ S) (hn₂ : n₂ ∈ S) (m : P.leviSubgroup)
      (he : (x n₂ : G) = (m : G) * (x n₁ : G) * (m : G)⁻¹) : n₂ = n₁ :=
    hDistinct n₁ n₂ hn₁ hn₂ (P.mul_inv_mem_levi_of_conj hSplit hI h hc n₁ n₂ m he)
  constructor
  · refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨n, P.coe_cartanLeviConjugate hSplit n h⟩
    · intro g hg
      have hGeo := RealReductiveGroup.splitRank_le_and_conj_of_conj_mem_levi
        hR h𝔥 h𝔥 P hSplit hReg (g : G) hg
      obtain ⟨n, hn, hgn⟩ := hGeo.2 rfl
      have hnN : n ∈ N := Subgroup.mem_normalizer_iff_map_conj_eq.mpr (by
        change (H).map (MulAut.conj n).toMonoidHom = H
        rw [← R.cartanSubgroup_conjSubalgebra, hn])
      let a : N := ⟨n, hnN⟩
      let k := r (leftQuotientMap L a)
      have hk : k ∈ S := hIn _
      have hka : (k : G) * (a : G)⁻¹ ∈ P.leviSubgroup := by
        have he : QuotientGroup.rightRel L a k := Quotient.exact (hr (leftQuotientMap L a)).symm
        have hm := QuotientGroup.rightRel_apply.mp he
        change ((k * a⁻¹ : N) : G) ∈ P.leviSubgroup at hm
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hm
      have hkg : (k : G) * (g : G)⁻¹ ∈ P.leviSubgroup := by
        rw [show (k : G) * (g : G)⁻¹ = ((k : G) * (a : G)⁻¹) * ((g : G) * (a : G)⁻¹)⁻¹ by group]
        exact P.leviSubgroup.mul_mem hka (P.leviSubgroup.inv_mem hgn)
      let m : P.leviSubgroup := ⟨(k : G) * (g : G)⁻¹, hkg⟩
      have hm : (x k : G) = (m : G) * ((g * (h : R.zeroGroup) * g⁻¹ : R.zeroGroup) : G) *
          (m : G)⁻¹ := by
        rw [show (x k : G) = (k : G) * (h : G) * (k : G)⁻¹ from
          P.coe_cartanLeviConjugate hSplit k h]
        simp only [m, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      refine ⟨x k, ⟨Finset.mem_image.mpr ⟨k, hk, rfl⟩, m, hm⟩, ?_⟩
      rintro y ⟨hy, m', hm'⟩
      obtain ⟨n', hn', rfl⟩ := Finset.mem_image.mp hy
      change x n' = x k
      congr 1
      apply hEq k n' hk hn' (m' * m⁻¹)
      rw [hm, hm']
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
  · intro n₁ hn₁ n₂ hn₂ he
    apply (hEq n₁ n₂ hn₁ hn₂ 1 _).symm
    simpa only [Subgroup.coe_one, one_mul, inv_one, mul_one] using
      congrArg (fun y : P.leviSubgroup => (y : G)) he.symm

end Langlands.RealReductive.ParabolicPair
