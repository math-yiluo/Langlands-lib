import Langlands.Covering.KazhdanPatterson.KPUltrametricLevel
import Langlands.Covering.KazhdanPatterson.KPLocalCellVectors
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.Covering.GenuineUnipotentLifts

/-!
# Small open subgroups of a cover of `GL_r` over an ultrametric field with an Iwahori factorization

Let `F` be a complete nontrivially normed field with ultrametric norm, `q : E → GL_r(F)` a
topological central extension which is a local homeomorphism, with kernel killed by an integer `n`
nonzero in `F`. Let `ũ` be a homomorphic lift of the upper unitriangular group `N`, `w ∈ E` an
element with `q(w) l q(w)⁻¹ ∈ N` for every lower unitriangular `l`, and `H` a subgroup of `E`
containing every element over the `n`-th power of a diagonal matrix and normalizing `ũ(N)`. Then
every neighbourhood of the identity of `E` contains an open subgroup `K'` such that every element
of `K'` is `h u l` with `h ∈ H ∩ K'`, `u ∈ ũ(N)` and `l ∈ w⁻¹ ũ(N) w ∩ K'`
(`exists_isKPCellFactorization`).

The subgroup is the lift through a local inverse of `q` of a small congruence subgroup
`ultrametricLevel`, and the factorization comes from the Iwahori factorization
`ultrametricLevel_factor`: the lifts of the unipotent factors are the canonical ones because the
lift `ũ` is continuous (`continuous_lift_of_isLocalHomeomorph`), and the diagonal factor is an
`n`-th power for a small level (`exists_eq_diagonalMatrixUnits_pow`).
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Filter Topology

section Lift

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
  [IsTopologicalGroup E] {q : E →* G}

/-- A local homeomorphism of groups admits, inside every neighbourhood `W` of the identity, an
open neighbourhood `V` of the identity on which it is injective and such that for every subgroup
`Γ` of the target contained in `q(V)` the set `V ∩ q⁻¹(Γ)` is a subgroup. -/
theorem exists_lift_nhds (hq : IsLocalHomeomorph q) {W : Set E} (hW : W ∈ 𝓝 (1 : E)) :
    ∃ V : Set E, IsOpen V ∧ (1 : E) ∈ V ∧ V ⊆ W ∧ IsOpen (q '' V) ∧
      (∀ x ∈ V, ∀ y ∈ V, q x = q y → x = y) ∧
      ∀ Γ : Subgroup G, (Γ : Set G) ⊆ q '' V →
        ∃ K : Subgroup E, (K : Set E) = V ∩ q ⁻¹' Γ := by
  obtain ⟨c, h1, hcq⟩ := hq 1
  set V₁ := c.source ∩ interior W with hV₁
  have hV₁n : V₁ ∈ 𝓝 (1 : E) :=
    Filter.inter_mem (c.open_source.mem_nhds h1) (interior_mem_nhds.mpr hW)
  have hinj : Set.InjOn q V₁ := by
    rw [hcq]
    exact c.injOn.mono Set.inter_subset_left
  obtain ⟨V₀, hV₀o, hV₀1, hmul⟩ := exists_open_nhds_one_mul_subset hV₁n
  have hV₀V₁ : V₀ ⊆ V₁ := fun x hx => by
    simpa using hmul (Set.mul_mem_mul hx hV₀1)
  set V := V₀ ∩ V₀⁻¹ with hV
  have hVo : IsOpen V := hV₀o.inter hV₀o.inv
  have hV1 : (1 : E) ∈ V := ⟨hV₀1, by simpa using hV₀1⟩
  have hVV₁ : V ⊆ V₁ := Set.inter_subset_left.trans hV₀V₁
  have hVmul : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V₁ := fun a ha b hb =>
    hmul (Set.mul_mem_mul ha.1 hb.1)
  have hVinv : ∀ a ∈ V, a⁻¹ ∈ V₁ := fun a ha => hV₀V₁ ha.2
  refine ⟨V, hVo, hV1, hVV₁.trans (Set.inter_subset_right.trans interior_subset),
    hq.isOpenMap V hVo, fun x hx y hy hxy => hinj (hVV₁ hx) (hVV₁ hy) hxy, fun Γ hΓ => ?_⟩
  have key : ∀ x ∈ V₁, q x ∈ Γ → x ∈ V := by
    intro x hx hxΓ
    obtain ⟨y, hy, hyx⟩ := hΓ hxΓ
    rw [← hinj (hVV₁ hy) hx hyx]
    exact hy
  exact ⟨{ carrier := V ∩ q ⁻¹' Γ
           mul_mem' := fun {a b} ha hb => by
             have hab : q (a * b) ∈ Γ := by
               rw [map_mul]
               exact Γ.mul_mem ha.2 hb.2
             exact ⟨key _ (hVmul a ha.1 b hb.1) hab, hab⟩
           one_mem' := ⟨hV1, by
             rw [Set.mem_preimage, map_one]
             exact Γ.one_mem⟩
           inv_mem' := fun {a} ha => by
             have h : q a⁻¹ ∈ Γ := by
               rw [map_inv]
               exact Γ.inv_mem ha.2
             exact ⟨key _ (hVinv a ha.1) h, h⟩ }, rfl⟩

end Lift

section Level

variable {r n : ℕ} {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  (hF : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {q : E →* GeneralLinear r F}

include hF in
/-- **Small open subgroups with a cell factorization.** Every neighbourhood of the identity of
the cover contains an open subgroup `K'` with `K' ⊆ (H ∩ K') ũ(N) (w⁻¹ ũ(N) w ∩ K')`. -/
theorem exists_isKPCellFactorization (hq : IsLocalHomeomorph q) (hn : (n : F) ≠ 0)
    (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ n = 1) (H : Subgroup E)
    (hH : ∀ (x : E) (d : Fin r → Fˣ),
      q x = GroupScheme.GeneralLinear.diagonalMatrixUnits F (d ^ n) → x ∈ H)
    (ũ : upperUnipotent r F →* E) (hũ : ∀ u, q (ũ u) = u)
    (hHN : ∀ h ∈ H, ∀ u ∈ ũ.range, h * u * h⁻¹ ∈ ũ.range) (w : E)
    (hw : ∀ l ∈ lowerUnipotent r F, q w * l * (q w)⁻¹ ∈ upperUnipotent r F)
    {W : Set E} (hW : W ∈ 𝓝 (1 : E)) :
    ∃ K' : Subgroup E, IsOpen (K' : Set E) ∧ (K' : Set E) ⊆ W ∧
      IsKPCellFactorization H ũ.range (ũ.range.map (MulAut.conj w⁻¹).toMonoidHom) K' := by
  have hũc : Continuous ũ :=
    Covering.GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph hq (powerMapOpenAtOne_upperUnipotent n hn) hc hk
      (upperUnipotent r F).subtype continuous_subtype_val ũ hũ
  obtain ⟨V, hVo, hV1, hVW, hqV, -, hsub⟩ := exists_lift_nhds hq hW
  -- the upper unipotent elements whose canonical lift lies in `V`
  have hb : ũ ⁻¹' V ∈ 𝓝 (1 : upperUnipotent r F) :=
    hũc.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hVo.mem_nhds hV1)
  rw [nhds_subtype, Filter.mem_comap] at hb
  obtain ⟨Ob, hOb, hObV⟩ := hb
  -- the lower unipotent elements whose canonical lift lies in `V`
  have hcl : Continuous fun u : upperUnipotent r F => w⁻¹ * ũ u * w :=
    (continuous_const.mul hũc).mul continuous_const
  have hl : (fun u : upperUnipotent r F => w⁻¹ * ũ u * w) ⁻¹' V ∈ 𝓝 (1 : upperUnipotent r F) :=
    hcl.continuousAt.preimage_mem_nhds (by
      show V ∈ 𝓝 (w⁻¹ * ũ 1 * w)
      rw [map_one, mul_one, inv_mul_cancel]
      exact hVo.mem_nhds hV1)
  rw [nhds_subtype, Filter.mem_comap] at hl
  obtain ⟨Oc', hOc', hOc'V⟩ := hl
  have hφ : Continuous fun g : GeneralLinear r F => q w * g * (q w)⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hOc : (fun g : GeneralLinear r F => q w * g * (q w)⁻¹) ⁻¹' Oc' ∈
      𝓝 (1 : GeneralLinear r F) :=
    hφ.continuousAt.preimage_mem_nhds (by
      show Oc' ∈ 𝓝 (q w * 1 * (q w)⁻¹)
      rw [mul_one, mul_inv_cancel]
      exact hOc')
  have hqV1 : q '' V ∈ 𝓝 (1 : GeneralLinear r F) :=
    hqV.mem_nhds ⟨1, hV1, map_one q⟩
  obtain ⟨ρ₀, hρ₀, hρ₀1, hΓ₀⟩ := exists_ultrametricLevel_subset hF
    (Filter.inter_mem (Filter.inter_mem hqV1 hOb) hOc)
  obtain ⟨ε, hε, hpow⟩ := exists_eq_diagonalMatrixUnits_pow (𝕜 := F) (r := r) n hn
  have hρ : 0 < min ρ₀ ε := lt_min hρ₀ hε
  have hρ1 : min ρ₀ ε ≤ 1 := (min_le_left _ _).trans hρ₀1
  have hmono : ∀ g ∈ ultrametricLevel hF r hρ hρ1, g ∈ ultrametricLevel hF r hρ₀ hρ₀1 :=
    fun g hg => ultrametricLevel_mono hF hρ hρ1 hρ₀ hρ₀1 (min_le_left _ _) hg
  obtain ⟨K', hK'⟩ := hsub (ultrametricLevel hF r hρ hρ1) fun g hg => (hΓ₀ (hmono g hg)).1.1
  have hmemK : ∀ x, x ∈ K' ↔ x ∈ V ∧ q x ∈ ultrametricLevel hF r hρ hρ1 := fun x => by
    rw [← SetLike.mem_coe, hK']
    rfl
  refine ⟨K', ?_, ?_, ?_⟩
  · rw [hK']
    exact hVo.inter ((isOpen_ultrametricLevel hF r hρ hρ1).preimage hq.continuous)
  · rw [hK']
    exact Set.inter_subset_left.trans hVW
  · intro k hk
    obtain ⟨-, hkΓ⟩ := (hmemK k).mp hk
    obtain ⟨nn, t, l, hnU, hnΓ, htd, htΓ, hlL, hlΓ, hfac⟩ := ultrametricLevel_factor hF hkΓ
    -- the canonical lift of the upper factor
    have hñK : ũ ⟨nn, hnU⟩ ∈ K' := by
      refine (hmemK _).mpr ⟨hObV ((hΓ₀ (hmono nn hnΓ)).1.2), ?_⟩
      rw [hũ]
      exact hnΓ
    -- the conjugated canonical lift of the lower factor
    let l' : upperUnipotent r F := ⟨q w * l * (q w)⁻¹, hw l hlL⟩
    have hqlt : q (w⁻¹ * ũ l' * w) = l := by
      rw [map_mul, map_mul, map_inv, hũ]
      change (q w)⁻¹ * (q w * l * (q w)⁻¹) * q w = l
      group
    have hltK : w⁻¹ * ũ l' * w ∈ K' := by
      refine (hmemK _).mpr ⟨hOc'V ((hΓ₀ (hmono l hlΓ)).2), ?_⟩
      rw [hqlt]
      exact hlΓ
    have hltN : w⁻¹ * ũ l' * w ∈ ũ.range.map (MulAut.conj w⁻¹).toMonoidHom := by
      refine ⟨ũ l', ⟨l', rfl⟩, ?_⟩
      change w⁻¹ * ũ l' * w⁻¹⁻¹ = _
      rw [inv_inv]
    -- the torus factor
    set tt := (ũ ⟨nn, hnU⟩)⁻¹ * k * (w⁻¹ * ũ l' * w)⁻¹ with htt
    have httK : tt ∈ K' := K'.mul_mem (K'.mul_mem (K'.inv_mem hñK) hk) (K'.inv_mem hltK)
    have hqtt : q tt = t := by
      rw [htt, map_mul, map_mul, map_inv, map_inv, hqlt, hũ, hfac]
      change nn⁻¹ * (nn * t * l) * l⁻¹ = t
      group
    obtain ⟨d, hd⟩ := hpow t htd fun i => by
      have h := (mem_ultrametricLevel hF).mp htΓ |>.1 i i
      rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
      exact h.trans_le (min_le_right _ _)
    have httH : tt ∈ H := hH tt d (hqtt.trans hd)
    refine ⟨⟨tt, httH⟩, httK, ⟨tt⁻¹ * ũ ⟨nn, hnU⟩ * tt, ?_⟩, ⟨_, hltN⟩, hltK, ?_⟩
    · simpa using hHN tt⁻¹ (H.inv_mem httH) (ũ ⟨nn, hnU⟩) ⟨_, rfl⟩
    · change k = tt * (tt⁻¹ * ũ ⟨nn, hnU⟩ * tt) * (w⁻¹ * ũ l' * w)
      rw [htt]
      group

end Level

end Langlands.KazhdanPatterson
