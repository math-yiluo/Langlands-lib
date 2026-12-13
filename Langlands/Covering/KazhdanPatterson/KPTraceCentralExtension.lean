import Langlands.Covering.KazhdanPatterson.KPTraceLocalCentre
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann

/-! # Continuous central character extension using compact representatives -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set
open scoped Pointwise _root_.Topology

variable {A G : Type*} [CommGroup A] [CommGroup G] [TopologicalSpace A] [TopologicalSpace G]
    [IsTopologicalGroup G] (j : A →* G) (χ : A →* ℂˣ) (C : Subgroup G) (K : Set A)

/-- Exclude the cosets of representatives where the prescribed value is far from one. -/
def characterRelationNeighborhood : Set G :=
  (j '' (K ∩ {a | (1 : ℝ) / 2 ≤ ‖(χ a : ℂ) - 1‖}) * (C : Set G))ᶜ

variable (hj : Continuous j) (hχ : Continuous χ) (hC : IsClosed (C : Set G))
  (hK : IsCompact K) (hker : C.comap j ≤ χ.ker)
  (hrep : ∀ a, ∃ b ∈ K, j b / j a ∈ C)

include hj hχ hC hK hker in
theorem characterRelationNeighborhood_mem : characterRelationNeighborhood j χ C K ∈ 𝓝 1 := by
  have hclosed : IsClosed {a | (1 : ℝ) / 2 ≤ ‖(χ a : ℂ) - 1‖} :=
    isClosed_le continuous_const ((Units.continuous_val.comp hχ).sub continuous_const).norm
  apply (hC.mul_left_of_isCompact ((hK.inter_right hclosed).image hj)).isOpen_compl.mem_nhds
  rintro ⟨_, ⟨a, ⟨_, ha⟩, rfl⟩, c, hc, he⟩
  have he' : j a = c⁻¹ := eq_inv_of_mul_eq_one_left he
  have h : χ a = 1 := hker (show j a ∈ C by rw [he']; exact C.inv_mem hc)
  change (1 : ℝ) / 2 ≤ ‖(χ a : ℂ) - 1‖ at ha
  norm_num [h] at ha

omit [IsTopologicalGroup G] [TopologicalSpace G] [TopologicalSpace A] in
include hker hrep in
theorem comap_sup_le_character_ker (L : Subgroup G)
    (hL : (L : Set G) ⊆ characterRelationNeighborhood j χ C K) :
    (C ⊔ L).comap j ≤ χ.ker := by
  have near (a : A) (ha : j a ∈ C ⊔ L) : ‖(χ a : ℂ) - 1‖ < 1 / 2 := by
    obtain ⟨b, hb, hba⟩ := hrep a
    have he : χ b = χ a := div_eq_one.mp (by rw [← map_div]; apply hker; rwa [Subgroup.mem_comap, map_div])
    obtain ⟨c, hc, l, hl, hcl⟩ := Subgroup.mem_sup_of_normal_left.mp ha
    by_contra! h
    apply hL hl
    refine ⟨j b, ⟨b, ⟨hb, ?_⟩, rfl⟩, (j b / j a * c)⁻¹, C.inv_mem (C.mul_mem hba hc), ?_⟩
    · change (1 : ℝ) / 2 ≤ ‖(χ b : ℂ) - 1‖
      rwa [he]
    · rw [mul_inv_eq_iff_eq_mul, mul_comm l, mul_assoc, hcl, div_mul_cancel]
  intro a ha
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [Units.val_one]
  apply complex_eq_one_of_forall_norm_pow_sub_one_le (ε := 1 / 2) (by norm_num)
  intro n
  have h := near (a ^ n) (by rw [map_pow]; exact (C ⊔ L).pow_mem ha n)
  simpa only [map_pow, Units.val_pow_eq_pow_val] using h.le

include hj hχ hC hK hker hrep in
/-- A character specified on the image of `j` modulo `C` extends continuously if arbitrarily
small subgroups complement that image locally, with the factor from `A` arbitrarily small. -/
theorem exists_continuous_character_of_compact_representatives
    (hsmall : ∀ U ∈ 𝓝 (1 : G), ∃ L : Subgroup G, (L : Set G) ⊆ U ∧
      ∀ V ∈ 𝓝 (1 : A), j '' V * (L : Set G) ∈ 𝓝 (1 : G)) :
    ∃ η : G →* ℂˣ, Continuous η ∧ C ≤ η.ker ∧ ∀ a, η (j a) = χ a := by
  obtain ⟨L, hL, hloc⟩ := hsmall _ (characterRelationNeighborhood_mem j χ C K hj hχ hC hK hker)
  let q := QuotientGroup.mk' (C ⊔ L)
  have hq : (q.comp j).ker ≤ χ.ker := by
    intro a ha
    apply comap_sup_le_character_ker j χ C K hker hrep L hL
    rw [Subgroup.mem_comap]
    exact (QuotientGroup.eq_one_iff (j a)).mp (MonoidHom.mem_ker.mp ha)
  obtain ⟨ψ, hψ⟩ := exists_complex_character_of_ker_le (q.comp j) χ hq
  let η := ψ.comp q
  have hη : C ⊔ L ≤ η.ker := by
    intro g hg
    change ψ (q g) = 1
    rw [show q g = 1 from (QuotientGroup.eq_one_iff _).mpr hg, map_one]
  refine ⟨η, continuous_of_continuousAt_one η ?_, le_sup_left.trans hη, hψ⟩
  intro W hW
  have hW' : W ∈ 𝓝 (χ 1) := by rwa [map_one, ← map_one η]
  change η ⁻¹' W ∈ 𝓝 (1 : G)
  refine Filter.mem_of_superset (hloc _ ((hχ.tendsto 1) hW')) ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, l, hl, rfl⟩
  change η (j a * l) ∈ W
  rw [map_mul, show η l = 1 from hη (Subgroup.mem_sup_right hl), mul_one,
    show η (j a) = χ a from hψ a]
  exact ha

include hj in
/-- A sufficient local condition for the extension theorem. Small subgroups need only
contain a neighborhood in the kernel of an auxiliary homomorphism, provided that `j`
supplies arbitrarily small lifts of points in its image near the identity. -/
theorem exists_small_subgroup_of_local_lifts {B : Type*} [Group B] (p : G →* B)
    (hsmall : ∀ U ∈ 𝓝 (1 : G), ∃ L : Subgroup G, (L : Set G) ⊆ U ∧
      ∀ᶠ g in 𝓝 (1 : G), p g = 1 → g ∈ L)
    (hlift : ∀ V ∈ 𝓝 (1 : A), ∀ᶠ g in 𝓝 (1 : G), ∃ a ∈ V, p (j a) = p g) :
    ∀ U ∈ 𝓝 (1 : G), ∃ L : Subgroup G, (L : Set G) ⊆ U ∧
      ∀ V ∈ 𝓝 (1 : A), j '' V * (L : Set G) ∈ 𝓝 (1 : G) := by
  intro U hU
  obtain ⟨L, hL, hkerL⟩ := hsmall U hU
  refine ⟨L, hL, ?_⟩
  intro V hV
  have ht : Tendsto (fun z : A × G => (j z.1)⁻¹ * z.2) (𝓝 (1, 1)) (𝓝 1) := by
    simpa using! ((hj.comp continuous_fst).inv.mul (continuous_snd (X := A) (Y := G))).tendsto (1, 1)
  obtain ⟨V', hV', W, hW, hVW⟩ := mem_nhds_prod_iff.mp (ht hkerL)
  filter_upwards [hW, hlift _ (inter_mem hV hV')] with g hg h
  obtain ⟨a, ⟨ha, ha'⟩, he⟩ := h
  have hmem : p ((j a)⁻¹ * g) = 1 → (j a)⁻¹ * g ∈ L := hVW (show (a, g) ∈ V' ×ˢ W from ⟨ha', hg⟩)
  exact ⟨j a, ⟨a, ha, rfl⟩, _, hmem (by rw [map_mul, map_inv, he, inv_mul_cancel]),
    mul_inv_cancel_left _ _⟩

end Langlands.KazhdanPatterson
