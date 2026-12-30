import Langlands.Endoscopy.Weighted.FacetOriginAverage
import Langlands.Endoscopy.Weighted.TameRootStage

/-! # Tame averaging over the image of inertia -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open LocalGalois LocalGalois.Separable IsLocalRing
open scoped NNReal
universe r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 60000

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

local notation "K" => SeparableClosure F
local notation "G" => Gal(K/F)
local notation "V" => sepClosureValuation F

variable {X : Type u} [MulAction Gal(SeparableClosure F/F) X] {U : Set X}

namespace TameParameters

private theorem inertia_weight (Q : Type u) [Fintype Q] (A : FieldFrame k F)
    (hn : ¬ ringChar k ∣ Nat.card Q) :
    ∃ w : K, (∑ _ : Q, w) = 1 ∧ V w ≤ 1 ∧ ∀ g : G, g w = w := by
  rw [Nat.card_eq_fintype_card] at hn
  have ha := A.isUnit_natCast hn
  let φ : fixedFieldIntegers F →+* K :=
    (sepClosureIntegers F).toSubring.subtype.comp (fixedFieldIntegerInclusion F)
  let w := φ ↑ha.unit⁻¹
  have hw : (Fintype.card Q : K) * w = 1 := by
    unfold w
    rw [← map_natCast φ, ← map_mul, show (Fintype.card Q : fixedFieldIntegers F) *
      ↑ha.unit⁻¹ = 1 from ha.unit.mul_inv, map_one]
  refine ⟨w, ?_, (fixedFieldIntegerInclusion F ↑ha.unit⁻¹).property, ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hw
  · intro g
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hw)
    rw [hw, ← map_natCast g, ← map_mul, hw, map_one]

/-- An inertia-stable parameter ball whose stabilizer is open has an
inertia-fixed point. Only the image of inertia in the finite quotient by
the coordinate level enters the averaging denominator. -/
theorem exists_inertia_fixed (p : TameParameters B U) (E : Subgroup G)
    (ho : IsOpen (E : Set G)) (hi : separableInertia F ≤ E)
    (stable : ∀ g ∈ E, ∀ x ∈ U, g • x ∈ U) :
    ∃ x ∈ U, ∀ g ∈ separableInertia F, g • x = x := by
  classical
  let J := p.level ⊓ E
  have hj : IsOpen (J : Set G) := p.isOpen.inter ho
  let _ : p.level.Normal := p.normal
  let _ : Finite (G ⧸ p.level) := Subgroup.quotient_finite_of_isOpen p.level p.isOpen
  let _ : p.level.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let π := QuotientGroup.mk' p.level
  let Q := (separableInertia F).map π
  let _ : Fintype Q := Fintype.ofFinite _
  have hrep (q : Q) : ∃ g ∈ separableInertia F, π g = q.val := q.property
  choose l hl hl' using hrep
  obtain ⟨x, hx, hfx, c, hd, hm⟩ :=
    p.least_displacement hj inf_le_left (fun g hg => stable g hg.2) l
  let z (q : Q) := l q • x
  have hz (q : Q) : z q ∈ U := stable _ (hi (hl q)) _ hx
  have hfixz (g : G) (hg : g ∈ J) (q : Q) : g • z q = z q := by
    have hh : (l q)⁻¹ * g * l q ∈ J := by
      refine ⟨?_, E.mul_mem (E.mul_mem (E.inv_mem (hi (hl q))) hg.2) (hi (hl q))⟩
      change (l q)⁻¹ * g * l q ∈ p.level
      simpa only [inv_inv] using p.normal.conj_mem g hg.1 (l q)⁻¹
    unfold z
    rw [← mul_smul, show g * l q = l q * ((l q)⁻¹ * g * l q) by group,
      mul_smul, hfx _ hh]
  let j (g : G) (hg : g ∈ separableInertia F) : Q := ⟨π g, g, hg, rfl⟩
  have hgz (g : G) (hg : g ∈ separableInertia F) (q : Q) :
      g • z q = z (j g hg * q) := by
    let b := l (j g hg * q)
    have hb : π b = π g * π (l q) := by
      rw [hl' q, show π b = _ from hl' (j g hg * q)]
      rfl
    have hh : b⁻¹ * (g * l q) ∈ J := by
      refine ⟨?_, hi ((separableInertia F).mul_mem
        ((separableInertia F).inv_mem (hl _)) ((separableInertia F).mul_mem hg (hl q)))⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change π _ = 1
      rw [map_mul, map_inv, map_mul, hb, inv_mul_cancel]
    change g • (l q • x) = b • x
    rw [← mul_smul, ← mul_inv_cancel_left b (g * l q), mul_smul, hfx _ hh]
  by_cases hc : c = 0
  · have hq (q) : z q = x := by
      apply p.bij.injOn (hz q) hx
      funext i
      exact sub_eq_zero.mp ((V).zero_iff.mp (nonpos_iff_eq_zero.mp ((hd q i).trans_eq hc)))
    refine ⟨x, hx, ?_⟩
    intro g hg
    exact (congrArg (g • ·) (hq 1).symm).trans ((hgz g hg 1).trans (hq _))
  have hc' : 0 < c := pos_iff_ne_zero.mpr hc
  obtain ⟨w, hw, hwle, hwg⟩ := inertia_weight Q A (B.not_dvd_card_inertia_map p.level p.tame)
  let a (i : Fin p.n) := ∑ q, w * p.f (z q) i
  have ha (i) : V (a i) < 1 := by
    apply (V).map_sum_lt' zero_lt_one
    intro q _
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hwle) (p.bij.mapsTo (hz q) i)
  obtain ⟨y, hy, hfy⟩ := p.bij.surjOn ha
  have hmean (i) : p.f y i = ∑ q, w * p.f (z q) i := congrFun hfy i
  have heq (g : G) (hg : g ∈ separableInertia F) (i) :
      p.f y i = ∑ q, g w * p.f (g • z q) i := by
    simp only [hmean, hwg, hgz g hg]
    exact (Equiv.sum_comp (Equiv.mulLeft (j g hg)) (fun q => w * p.f (z q) i)).symm
  have hfix : ∀ g ∈ J, g • y = y := by
    intro g hg
    apply p.bij.injOn (stable g hg.2 _ hy) hy
    funext i
    rw [p.definedOver g hg.1 y hy, hmean, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_mul, hwg, ← p.definedOver g hg.1 _ (hz q), hfixz g hg q]
  have hdy (i) : V (p.f y i - p.f x i) ≤ c := by
    rw [hmean, ← mean_sub (fun _ : Q => w) (fun q => p.f (z q) i) _ hw]
    apply (V).map_sum_le
    intro q _
    rw [map_mul]
    exact (mul_le_of_le_one_left' hwle).trans (hd q i)
  exfalso
  apply hm hc' y hy hfix
  intro q i
  apply p.improve (l q) (fun _ : Q => w) hw _ hx hy z hz hmean (heq _ (hl q)) hc' hdy hd i
  intro _
  rw [hwg]
  exact hwle

end TameParameters
end Langlands.Endoscopy.Weighted.Facet.OriginFibre
