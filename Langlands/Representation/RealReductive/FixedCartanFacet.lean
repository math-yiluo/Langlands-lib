import Langlands.Representation.RealReductive.FixedRealCartanChamber
import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.CartanChamberRay

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
open Filter _root_.Topology
variable {R} {α : 𝔱 →ₗ[ℝ] ℂ}
local notation "L" => R.splitCartanInclusion 𝔱
local notation "F" => (𝔱 →ₗ[ℝ] ℂ)
variable {k : R.cartanSubgroup 𝔱} {d Z : ↥(𝔱.toSubmodule ⊓ R.pSpace)}
  {t : Finset (𝔱 →ₗ[ℝ] ℂ)} {β : 𝔱 →ₗ[ℝ] ℂ}

/-- Relative interior condition for a defining wall of the fixed chamber. -/
structure IsFixedCartanFacet (t : Finset F) (α : F) (Z : ↥S) : Prop where
  mem : α ∈ t
  zero : R.cartanSplitRoot 𝔱 α Z = 0
  strict : ∀ γ ∈ t, γ ≠ α → 0 < R.cartanSplitRoot 𝔱 γ Z

private theorem IsFixedCartanFacet.nonneg (hf : R.IsFixedCartanFacet t α Z)
    (hb : R.IsFixedWallBasis k d t) (hβ : β ∈ R.fixedPositiveRoots k d)
    (hz : R.cartanSplitRoot 𝔱 β Z = 0)
    (Y : ↥S) (hy : R.cartanSplitRoot 𝔱 α Y = 0) : 0 ≤ R.cartanSplitRoot 𝔱 β Y := by
  let f := R.cartanSplitRoot 𝔱
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ γ ∈ t, 0 ≤ f γ (Z + s • Y) := by
    refine t.finite_toSet.eventually_all.mpr ?_
    intro γ hγ
    by_cases he : γ = α
    · subst γ
      exact Eventually.of_forall fun s => by simp only [f, map_add, map_smul, hf.zero, hy, smul_zero, add_zero, le_refl]
    have h : Continuous (fun s : ℝ => f γ Z + s * f γ Y) := by fun_prop
    have hp : 0 < f γ Z + 0 * f γ Y := by simpa only [zero_mul, add_zero] using hf.strict γ hγ he
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with s hs
    rw [map_add, map_smul, smul_eq_mul]
    exact le_of_lt hs
  obtain ⟨s, hs, hp⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have h := hb.defines _ hs β hβ
  rw [map_add, hz, zero_add, map_smul, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hp

theorem IsFixedCartanFacet.eq_or_neg (hf : R.IsFixedCartanFacet t α Z)
    (hb : R.IsFixedWallBasis k d t) (ht : R.IsThetaStableCartan 𝔱)
    (hβ : β ∈ R.fixedPositiveRoots k d) (hz : R.cartanSplitRoot 𝔱 β Z = 0) :
    β = α ∨ β = -α := by
  have ha := hb.positive α hf.mem
  let f := R.cartanSplitRoot 𝔱
  have hne : f α d ≠ 0 := ha.2.ne'
  have he (Y : ↥S) : f β Y = f β d / f α d * f α Y := by
    let U := Y - (f α Y / f α d) • d
    have hu : f α U = 0 := by
      dsimp only [U]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
    have hn := hf.nonneg hb hβ hz (-U) (by rw [map_neg, hu, neg_zero])
    rw [map_neg, neg_nonneg] at hn
    have hx : f β U = 0 := le_antisymm hn (hf.nonneg hb hβ hz U hu)
    dsimp only [U] at hx
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hx
    rw [hx]; ring
  refine R.hasReducedCartanRoots ht (r := f β d / f α d) ha.1.1.1 hβ.1.1.1 ?_
  ext X
  apply Complex.ext
  · obtain ⟨K, D, hk, hd, rfl⟩ := exists_cartan_compact_add_split ht X
    rw [LinearMap.smul_apply, Complex.smul_re, smul_eq_mul, map_add, map_add, Complex.add_re,
      Complex.add_re, cartanRoot_re_eq_zero_of_mem_realKAlgebra ht ha.1.1.1 K hk,
      cartanRoot_re_eq_zero_of_mem_realKAlgebra ht hβ.1.1.1 K hk, zero_add, zero_add]
    exact he ⟨D, D.property, hd⟩
  · rw [LinearMap.smul_apply, Complex.smul_im, ha.1.1.2, hβ.1.1.2, smul_zero]

open private eventually_chamberBasePoint from Langlands.Representation.RealReductive.CartanChamberRay

/-- A compact displacement avoiding all accidental phase cancellations. -/
theorem exists_compact_fixed_root_translate (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) (hk : ((k : R.zeroGroup) : G) ∈ R.maximalCompact) :
    ∃ (K : 𝔱) (l : R.cartanSubgroup 𝔱), (K : R.lieAlgebra) ∈ R.realKAlgebra ∧
      ((l : R.zeroGroup) : G) = ((k : R.zeroGroup) : G) * R.cartanSlice 𝔱 K ∧
      ((l : R.zeroGroup) : G) ∈ R.maximalCompact ∧
      ∀ β, R.IsCartanRoot 𝔱 β → ((R.cartanRootCharacter 𝔱 β l : ℂ) = 1 ↔ R.IsFixedRealRoot k β) := by
  obtain ⟨Y, hy⟩ := eventually_chamberBasePoint ht k 0
  obtain ⟨s, hs⟩ := hy.exists
  obtain ⟨K, D, hK, hD, he⟩ := exists_cartan_compact_add_split ht (s • Y)
  have hm : (K : R.lieAlgebra) ∈ R.lieZeroGroup :=
    (R.mem_lieZeroGroup_iff_exp _).mpr (by rw [h₀]; trivial)
  let y := cartanExponential ht (Multiplicative.ofAdd ⟨K, K.property, hm⟩)
  refine ⟨K, k * y, hK, rfl, R.maximalCompact.mul_mem hk (R.exp_mem_maximalCompact hK), ?_⟩
  intro β hb
  rw [map_mul, Units.val_mul, cartanRootCharacter_eq_exp_of_coe_eq_exp ht hb K y rfl]
  have hr := cartanRoot_re_eq_zero_of_mem_realKAlgebra ht hb K hK
  constructor
  · intro h
    by_contra hn
    apply (hs β hb).1 hn
    rw [← he, map_add, Complex.add_im, cartanRoot_im_eq_zero_of_mem_pSpace ht hb D hD, add_zero,
      show ((β K).im : ℂ) * Complex.I = β K by simpa [hr] using Complex.re_add_im (β K)]
    exact h
  · intro h
    rw [h.2, Units.val_one, one_mul, show β K = 0 from Complex.ext hr (h.1.2 _), Complex.exp_zero]

private theorem IsFixedCartanFacet.vanish (hf : R.IsFixedCartanFacet t α Z)
    (hb : R.IsFixedWallBasis k d t) (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hg : R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val)) (hβ : R.IsFixedRealRoot k β) :
    R.cartanSplitRoot 𝔱 β Z = 0 ↔ β = α ∨ β = -α := by
  constructor
  · intro hz
    rcases (hβ.split_ne_zero h₀ ht hg).lt_or_gt with hp | hp
    · have hpos : -β ∈ R.fixedPositiveRoots k d := ⟨hβ.neg ht, by
        rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_pos]; exact hp⟩
      have hn : R.cartanSplitRoot 𝔱 (-β) Z = 0 := by
        rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_eq_zero]; exact hz
      rcases hf.eq_or_neg hb ht hpos hn with h | h
      · exact Or.inr (neg_eq_iff_eq_neg.mp h)
      exact Or.inl (neg_injective h)
    exact hf.eq_or_neg hb ht ⟨hβ, hp⟩ hz
  · rintro (rfl | rfl)
    · exact hf.zero
    rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_eq_zero]; exact hf.zero

/-- For a generic compact translate, the only singularities along the
split part are the hyperplanes of the fixed real roots. -/
theorem fixed_root_split_translate (ht : R.IsThetaStableCartan 𝔱)
    {l : R.cartanSubgroup 𝔱} (hl : ((l : R.zeroGroup) : G) ∈ R.maximalCompact)
    (hc : ∀ γ, R.IsCartanRoot 𝔱 γ → ((R.cartanRootCharacter 𝔱 γ l : ℂ) = 1 ↔ R.IsFixedRealRoot k γ))
    (hβ : R.IsCartanRoot 𝔱 β) :
    (R.cartanRootCharacter 𝔱 β l : ℂ) * Complex.exp (β (L Z)) = 1 ↔
      R.IsFixedRealRoot k β ∧ R.cartanSplitRoot 𝔱 β Z = 0 := by
  have him := cartanRoot_im_eq_zero_of_mem_pSpace ht hβ (L Z) Z.property.2
  have he (hz : R.cartanSplitRoot 𝔱 β Z = 0) : β (L Z) = 0 := Complex.ext hz him
  constructor
  · intro hm
    have hn := congrArg norm hm
    have hu : ‖(R.cartanRootCharacter 𝔱 β l : ℂ)‖ = 1 :=
      R.norm_cartanRootCharacter_compactPart β ⟨l, l.property, hl⟩
    rw [norm_mul, hu, one_mul, norm_one, Complex.norm_exp, Real.exp_eq_one_iff] at hn
    rw [he hn, Complex.exp_zero, mul_one] at hm
    exact ⟨(hc β hβ).mp hm, hn⟩
  · rintro ⟨hf, hz⟩
    rw [(hc β hβ).mpr hf, he hz, Complex.exp_zero, one_mul]

/-- A relative interior point of any defining facet gives a rank-one
wall after the same generic compact shift. -/
theorem IsFixedCartanFacet.exists_rankOneCartanWall (hf : R.IsFixedCartanFacet t α Z)
    (hb : R.IsFixedWallBasis k d t) (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hg : R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val))
    {l : R.cartanSubgroup 𝔱} (hl : ((l : R.zeroGroup) : G) ∈ R.maximalCompact)
    (hc : ∀ γ, R.IsCartanRoot 𝔱 γ → ((R.cartanRootCharacter 𝔱 γ l : ℂ) = 1 ↔ R.IsFixedRealRoot k γ)) :
    ∃ b : R.cartanSubgroup 𝔱, ((b : R.zeroGroup) : G) = ((l : R.zeroGroup) : G) * R.exp Z.val ∧
      RealCartanRootTriple.IsRankOneCartanWall α b := by
  have hm : Z.val ∈ R.lieZeroGroup :=
    (R.mem_lieZeroGroup_iff_exp _).mpr (by rw [h₀]; trivial)
  let y := cartanExponential ht (Multiplicative.ofAdd ⟨Z.val, Z.property.1, hm⟩)
  refine ⟨l * y, rfl, fun β hβ => ?_⟩
  rw [map_mul, Units.val_mul, cartanRootCharacter_eq_exp_of_coe_eq_exp ht hβ (L Z) y rfl,
    fixed_root_split_translate ht hl hc hβ]
  constructor
  · exact fun h => (hf.vanish hb h₀ ht hg h.1).mp h.2
  · intro h
    have ha := (hb.positive α hf.mem).1
    have hfix : R.IsFixedRealRoot k β := h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ ha.neg ht)
    exact ⟨hfix, (hf.vanish hb h₀ ht hg hfix).mpr h⟩

end Langlands.RealReductive.RealReductiveGroup
