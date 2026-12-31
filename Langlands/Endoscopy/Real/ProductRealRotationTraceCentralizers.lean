import Langlands.Endoscopy.Real.ProductRealRotationTraceSupport

/-! # Local conjugacy from nearby commuting pairs -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open RealReductive RealReductive.RealReductiveGroup QuotientIntegration Filter
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

local notation "H" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
variable {D : Type w} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (ι : R.zeroGroup →* D) (b : D)
open private eventually_image from Langlands.Endoscopy.Real.ProductRealRotationTraceSupport

/-- Elements with a commuting partner in the image of the prescribed set. -/
def commutesWithImage (ι : R.zeroGroup →* D) (U : Set R.zeroGroup) : Set D :=
  {x | ∃ y ∈ U, Commute x (ι y)}

include hc ht in
theorem eventually_mem_saturation_of_commutesWithImage (hi : Topology.IsEmbedding ι)
    (hb : ∀ t : H, ∃ a : H, b⁻¹ * ι t.val * b = ι a.val)
    {t : H} (hr : R.IsRegular (t.val : G)) {V : Set H} (hV : V ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 t.val, ∀ᶠ x in 𝓝 b, x ∈ commutesWithImage ι W →
      (∀ g, b⁻¹ * (ι g * x * (ι g)⁻¹) ∈ Set.range ι) → x ∈ cartanCosetSaturation ι b V := by
  have hv : ∀ᶠ k in 𝓝 (1 : R.zeroGroup), k ∈ N → k ∈ Subtype.val '' V := by
    have hv' := eventually_image (f := (Subtype.val : H → R.zeroGroup)) Topology.IsInducing.subtypeVal hV
    filter_upwards [eventually_cartan_of_normalizer hc ht,hv'] with k hk hk' hn
    exact hk' ⟨⟨k,hk hn⟩,rfl⟩
  have hv' := eventually_image hi.isInducing hv
  rw [map_one] at hv'
  let K (p : D × R.zeroGroup) := b⁻¹ * (ι p.2 * p.1 * (ι p.2)⁻¹)
  have htend : Tendsto K (𝓝 (b,1)) (𝓝 1) := by
    have h : Continuous K := continuous_const.mul
      (((hi.continuous.comp continuous_snd).mul continuous_fst).mul (hi.continuous.comp continuous_snd).inv)
    exact h.tendsto' _ _ (by simp [K])
  obtain ⟨B,hB,U,hU,hBU⟩ := mem_nhds_prod_iff.mp (htend.eventually hv')
  refine ⟨_,eventually_exists_cartanConj hc ht hr hU,?_⟩
  filter_upwards [hB] with x hx hx' hxg
  obtain ⟨y,⟨g,hg,a,ha,hay⟩,hy⟩ := hx'
  let z := ι g * x * (ι g)⁻¹
  have hz : Commute z (ι a.val) := by
    rw [← hay,map_mul,map_mul,map_inv]
    exact hy.map (MulAut.conj (ι g)).toMonoidHom
  obtain ⟨k,hk,hek⟩ := (show K (x,g) ∈ Set.range ι → _ from
    hBU (show (x,g) ∈ B ×ˢ U from ⟨hx,hg⟩)) (hxg g)
  change ι k = b⁻¹ * z at hek
  obtain ⟨a',ha'⟩ := hb a
  have hka : k * a.val * k⁻¹ = a'.val := by
    apply hi.injective
    rw [map_mul,map_mul,map_inv,hek,← ha',mul_assoc b⁻¹ z,hz.eq]
    group
  have hn : k ∈ N := Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    (R.map_cartanSubgroup_conj_eq_of_regular hc ht.isThetaStableCartan.1 ht.isThetaStableCartan.1
      ha a.property a'.property k hka)
  obtain ⟨c,hc',rfl⟩ := hk hn
  exact ⟨g,c,hc',(inv_mul_eq_iff_eq_mul.mp hek.symm)⟩

include hc ht in
theorem eventually_mem_saturation_of_commuting_limit (hi : Topology.IsEmbedding ι)
    (hb : ∀ t : H, ∃ a : H, b⁻¹ * ι t.val * b = ι a.val)
    {t : H} (hr : R.IsRegular (t.val : G)) {V : Set H} (hV : V ∈ 𝓝 1)
    {X : Type*} {l : Filter X} {x y : X → D} (hx : Tendsto x l (𝓝 b))
    (hy : Tendsto y l (𝓝 (ι t.val))) (hcmt : ∀ᶠ i in l, Commute (x i) (y i))
    (hyi : ∀ᶠ i in l, y i ∈ Set.range ι)
    (hxi : ∀ᶠ i in l, ∀ g, b⁻¹ * (ι g * x i * (ι g)⁻¹) ∈ Set.range ι) :
    ∀ᶠ i in l, x i ∈ cartanCosetSaturation ι b V := by
  obtain ⟨W,hW,h⟩ := eventually_mem_saturation_of_commutesWithImage hc ht ι b hi hb hr hV
  filter_upwards [hx.eventually h,hy.eventually (eventually_image hi.isInducing hW),hcmt,hyi,hxi]
    with i hi' hw hcomm hy' hx'
  obtain ⟨a,ha,he⟩ := hw hy'
  exact hi' ⟨a,ha,he.symm ▸ hcomm⟩ hx'

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
