import Langlands.Representation.RealReductive.CartanConjugationSections
import Langlands.Representation.RealReductive.CartanWeylFinite
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Local conjugation in a coset by taking regular squares -/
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

include hc ht in
theorem eventually_cartan_of_normalizer :
    ∀ᶠ g in 𝓝 (1 : R.zeroGroup), g ∈ N → g ∈ H := by
  have : Finite (R.cartanWeylGroup 𝔥) := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hc) ht.isThetaStableCartan
  have : ((H).subgroupOf N).FiniteIndex := ⟨show Nat.card (R.cartanWeylGroup 𝔥) ≠ 0 from
    Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩⟩
  have ho := ((H).subgroupOf N).isOpen_of_isClosed_of_finiteIndex
    ((R.isClosed_cartanSubgroup 𝔥).preimage (continuous_subtype_val (p := (· ∈ N))))
  apply eventually_nhdsWithin_iff.mp
  exact (eventually_nhds_subtype_iff (N : Set R.zeroGroup) 1 (· ∈ H)).mp
    (ho.mem_nhds (one_mem _))

include hc ht in
theorem eventually_exists_cartanConj {t : H} (hr : R.IsRegular (t.val : G))
    {U : Set R.zeroGroup} (hU : U ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 t.val, ∃ g ∈ U, ∃ a : H, R.IsRegular (a.val : G) ∧ g * y * g⁻¹ = a.val := by
  let z := (leftQuotientMap H 1,t)
  have he : R.cartanConjOrbit hc ht.isThetaStableCartan.1 z = t.val := by
    simp [z,R.cartanConjOrbit_mk]
  obtain ⟨s,hs,hsc,hse,_⟩ := R.exists_cartanConjOrbit_section hc ht.isThetaStableCartan.1 z hr
  rw [he] at hs hsc hse
  have hq := (leftQuotient_isOpenQuotientMap H).isOpenMap.image_mem_nhds hU
  have h₁ : ∀ᶠ y in 𝓝 t.val, (s y).1 ∈ leftQuotientMap H '' U :=
    hsc.fst.tendsto.eventually (by rw [hs]; exact hq)
  have h₂ : ∀ᶠ y in 𝓝 t.val, R.IsRegular ((s y).2.val : G) :=
    hsc.snd.tendsto.eventually (by
      rw [hs]
      exact (R.isOpen_regularZeroGroup.preimage (continuous_subtype_val (p := (· ∈ H)))).mem_nhds hr)
  filter_upwards [h₁,h₂,hse] with y hy ha hsy
  obtain ⟨g,hg,he'⟩ := hy
  refine ⟨g,hg,(s y).2,ha,?_⟩
  have hy' : g⁻¹ * (s y).2.val * g = y := by
    rw [← R.cartanConjOrbit_mk hc ht.isThetaStableCartan.1 g (s y).2]
    change R.cartanConjOrbit _ _ (leftQuotientMap H g,_) = _
    rw [he',Prod.mk.eta,hsy]
  calc
    _ = g * (g⁻¹ * (s y).2.val * g) * g⁻¹ := by rw [hy']
    _ = _ := by group

variable {D : Type w} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (ι : R.zeroGroup →* D) (b : D)

/-- Conjugates of a left translate by `b` of a neighborhood in the Cartan. -/
def cartanCosetSaturation (ι : R.zeroGroup →* D) (b : D) (V : Set H) : Set D :=
  {x | ∃ g : R.zeroGroup, ∃ t ∈ V, ι g * x * (ι g)⁻¹ = b * ι t.val}

private theorem eventually_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) {x : X} {V : Set X} (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (f x), y ∈ Set.range f → y ∈ f '' V :=
  eventually_nhdsWithin_iff.mp (hf.image_mem_nhdsWithin hV)

include hc ht in
/-- If the square is regular in the Cartan and `b` carries the Cartan back to itself,
then nearby points satisfying the two component conditions meet the translated patch. -/
theorem eventually_mem_cartanCosetSaturation (hi : Topology.IsEmbedding ι)
    (hb : ∀ t : H, ∃ a : H, b⁻¹ * ι t.val * b = ι a.val)
    {t : H} (hsq : b ^ 2 = ι t.val) (hr : R.IsRegular (t.val : G))
    {V : Set H} (hV : V ∈ 𝓝 1) :
    ∀ᶠ x in 𝓝 b, x ^ 2 ∈ Set.range ι →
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
  have hnear := eventually_image hi.isInducing (eventually_exists_cartanConj hc ht hr hU)
  rw [← hsq] at hnear
  have hpow : Continuous (fun x : D => x ^ 2) := continuous_id.pow 2
  filter_upwards [hB,(hpow.tendsto b).eventually hnear] with x hx hx' hs hxg
  obtain ⟨y,⟨g,hg,a,ha,hay⟩,hy⟩ := hx' hs
  let z := ι g * x * (ι g)⁻¹
  have hz : z ^ 2 = ι a.val := by
    rw [← hay,map_mul,map_mul,map_inv,hy]
    unfold z
    simp only [sq]; group
  obtain ⟨k,hk,hek⟩ := (show K (x,g) ∈ Set.range ι → _ from
    hBU (show (x,g) ∈ B ×ˢ U from ⟨hx,hg⟩)) (hxg g)
  change ι k = b⁻¹ * z at hek
  obtain ⟨a',ha'⟩ := hb a
  have hka : k * a.val * k⁻¹ = a'.val := by
    apply hi.injective
    rw [map_mul,map_mul,map_inv,hek,← ha',← hz]
    group
  have hn : k ∈ N := Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    (R.map_cartanSubgroup_conj_eq_of_regular hc ht.isThetaStableCartan.1 ht.isThetaStableCartan.1
      ha a.property a'.property k hka)
  obtain ⟨c,hc',rfl⟩ := hk hn
  exact ⟨g,c,hc',(inv_mul_eq_iff_eq_mul.mp hek.symm)⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
