import Langlands.BushnellKutzko.FiniteCharacterPropagation
import Langlands.BushnellKutzko.PositiveDepthIntertwining
import Langlands.BushnellKutzko.PositiveDepthCharacterStepReduction
import Langlands.BushnellKutzko.SimpleCharacterJNormalizer
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.ZeroDepthCharacterStepConstruction

/-! # Positive-depth character propagation -/

noncomputable section

open ValuativeRel
open scoped commutatorElement

namespace Langlands.BushnellKutzko

universe uG uW uF uπ

private theorem characterPropagation_of_finiteIndex_normal {G : Type uG} [Group G]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W)
    (H J K D : Subgroup G) [D.Normal] [D.FiniteIndex] (hDH : D ≤ H)
    (ζ : H →* ℂˣ) (χ : K →* ℂˣ) (hD : ∀ (d : D), ζ ⟨d, hDH d.2⟩ = 1)
    (hJN : J ≤ characterNormalizerSubgroup ζ) (hI : characterSelfIntertwining ζ ⊆ (J : Set G))
    (hsep : ∀ k ∈ J, k ∉ H → ∃ j ∈ J, ∃ h : ⁅j, k⁆ ∈ H, ζ ⟨_, h⟩ ≠ 1)
    (hmatch : ∀ (k : K) (hk : (k : G) ∈ H), χ k = ζ ⟨_, hk⟩)
    {v : W} (hv : v ≠ 0) (hvζ : ∀ h : H, ρ h v = (ζ h : ℂ) • v) :
    ∃ w : W, w ≠ 0 ∧ ∀ k : K, ρ k w = (χ k : ℂ) • w := by
  let p := QuotientGroup.mk' D
  let Hq := H.map p
  let Jq := J.map p
  let Kq := K.map p
  have hpker : p.ker = D := QuotientGroup.ker_mk' D
  have hmap (x : G) : p x ∈ Hq ↔ x ∈ H := by
    have hker : p.ker ≤ H := hpker.symm ▸ hDH
    change x ∈ Hq.comap p ↔ _
    rw [Subgroup.comap_map_eq_self hker]
  have hker (T : Subgroup G) (ξ : T →* ℂˣ) (hξ : ∀ t : T, (t : G) ∈ D → ξ t = 1) :
      (p.subgroupMap T).ker ≤ ξ.ker := by
    intro t ht
    apply MonoidHom.mem_ker.mpr
    apply hξ
    have hp : (t : G) ∈ p.ker := by
      exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp ht))
    exact hpker ▸ hp
  let ζq := (p.subgroupMap H).liftOfSurjective (p.subgroupMap_surjective H)
    ⟨ζ, hker H ζ (fun t ht => hD ⟨t, ht⟩)⟩
  let χq := (p.subgroupMap K).liftOfSurjective (p.subgroupMap_surjective K)
    ⟨χ, hker K χ (fun t ht => (hmatch t (hDH ht)).trans (hD ⟨t, ht⟩))⟩
  have hζq (h : H) : ζq (p.subgroupMap H h) = ζ h := by simp [ζq]
  have hχq (k : K) : χq (p.subgroupMap K k) = χ k := by simp [χq]
  have hconj (g x : G) : p (g * x * g⁻¹) = p g * p x * (p g)⁻¹ := by simp only [map_mul, map_inv]
  have hval (g : G) (h : H) (hh : g * (h : G) * g⁻¹ ∈ H)
      (hq : p g * (p.subgroupMap H h : G ⧸ D) * (p g)⁻¹ ∈ Hq) :
      ζq ⟨_, hq⟩ = ζ ⟨_, hh⟩ := by
    rw [← hζq ⟨_, hh⟩]
    congr 1
  have hJNq : Jq ≤ characterNormalizerSubgroup ζq := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := hg
    have hxN := hJN hx
    refine ⟨Subgroup.mem_normalizer_iff.mpr (fun a => ?_), ?_⟩
    · obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective D a
      rw [← hconj, hmap, hmap]
      exact Subgroup.mem_normalizer_iff.mp hxN.1 b
    · intro a ha
      obtain ⟨b, rfl⟩ := p.subgroupMap_surjective H a
      have hb := (Subgroup.mem_normalizer_iff.mp hxN.1 (b : G)).mp b.2
      exact (hval x b hb ha).trans ((hxN.2 b hb).trans (hζq b).symm)
  have hIq : characterSelfIntertwining ζq ⊆ (Jq : Set (G ⧸ D)) := by
    intro g hg
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D g
    refine ⟨x, hI (show x ∈ characterSelfIntertwining ζ from ?_), rfl⟩
    intro h hh
    have hq : p x * (p.subgroupMap H h : G ⧸ D) * (p x)⁻¹ ∈ Hq := by
      change p x * p (h : G) * (p x)⁻¹ ∈ Hq
      rw [← hconj]
      exact (hmap _).mpr hh
    exact (hval x h hh hq).symm.trans ((hg (p.subgroupMap H h) hq).trans (hζq h))
  have hsepq : ∀ k ∈ Jq, k ∉ Hq → ∃ j ∈ Jq, ∃ h : ⁅j, k⁆ ∈ Hq, ζq ⟨_, h⟩ ≠ 1 := by
    intro k hk hkh
    obtain ⟨x, hx, rfl⟩ := hk
    obtain ⟨y, hy, h, hv⟩ := hsep x hx (fun h => hkh ((hmap x).mpr h))
    have he : p ⁅y, x⁆ = ⁅p y, p x⁆ := map_commutatorElement p y x
    have hq : ⁅p y, p x⁆ ∈ Hq := he ▸ (hmap _).mpr h
    refine ⟨p y, ⟨y, hy, rfl⟩, hq, ?_⟩
    rw [show (⟨_, hq⟩ : Hq) = p.subgroupMap H ⟨_, h⟩ from Subtype.ext he.symm, hζq]
    exact hv
  have hmatchq (k : Kq) (hk : (k : G ⧸ D) ∈ Hq) : χq k = ζq ⟨_, hk⟩ := by
    obtain ⟨x, rfl⟩ := p.subgroupMap_surjective K k
    have hx : (x : G) ∈ H := (hmap _).mp hk
    rw [hχq, show (⟨_, hk⟩ : Hq) = p.subgroupMap H ⟨_, hx⟩ from Subtype.ext rfl, hζq]
    exact hmatch x hx
  let X := FiniteVectors.orbitSubrepresentation ρ v
  let vX : X.toSubmodule := ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩
  have hvD (d : G) (hd : d ∈ D) : ρ d v = v := by
    simpa only [hD ⟨d, hd⟩, Units.val_one, one_smul] using hvζ ⟨d, hDH hd⟩
  let ρq : Representation ℂ (G ⧸ D) X.toSubmodule := QuotientGroup.lift D X.toRepresentation (by
    intro d hd
    apply MonoidHom.mem_ker.mpr
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact Clifford.apply_eq_of_mem_orbitSpan ρ D hvD w.2 hd)
  have hvq (h : Hq) : ρq h vX = (ζq h : ℂ) • vX := by
    obtain ⟨a, rfl⟩ := p.subgroupMap_surjective H h
    rw [hζq]
    exact Subtype.ext (hvζ a)
  obtain ⟨w, hw, hwχ⟩ := finiteCharacterPropagation (G ⧸ D) X.toSubmodule ρq Hq Jq Kq ζq χq
    hJNq hIq hsepq hmatchq ⟨vX, fun h => hv (congrArg Subtype.val h), hvq⟩
  refine ⟨(w : W), fun e => hw (Subtype.ext e), fun k => ?_⟩
  have h := hwχ (p.subgroupMap K k)
  rw [hχq] at h
  exact congrArg Subtype.val h

private theorem characterPropagation_in_subgroup {G : Type uG} [Group G]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W)
    (U H J K D : Subgroup G) [(D.subgroupOf U).Normal] [(D.subgroupOf U).FiniteIndex]
    (hHU : H ≤ U) (hJU : J ≤ U) (hKU : K ≤ U) (hDH : D ≤ H)
    (ζ : H →* ℂˣ) (χ : K →* ℂˣ) (hD : ∀ (d : D), ζ ⟨d, hDH d.2⟩ = 1)
    (hJN : J ≤ characterNormalizerSubgroup ζ)
    (hI : ∀ g ∈ U, g ∈ characterSelfIntertwining ζ → g ∈ J)
    (hsep : ∀ k ∈ J, k ∉ H → ∃ j ∈ J, ∃ h : ⁅j, k⁆ ∈ H, ζ ⟨_, h⟩ ≠ 1)
    (hmatch : ∀ (k : K) (hk : (k : G) ∈ H), χ k = ζ ⟨_, hk⟩)
    {v : W} (hv : v ≠ 0) (hvζ : ∀ h : H, ρ h v = (ζ h : ℂ) • v) :
    ∃ w : W, w ≠ 0 ∧ ∀ k : K, ρ k w = (χ k : ℂ) • w := by
  let H' := H.subgroupOf U
  let J' := J.subgroupOf U
  let K' := K.subgroupOf U
  let eH := Subgroup.subgroupOfEquivOfLe hHU
  let eK := Subgroup.subgroupOfEquivOfLe hKU
  let ζ' := ζ.comp eH.toMonoidHom
  let χ' := χ.comp eK.toMonoidHom
  have hJN' : J' ≤ characterNormalizerSubgroup ζ' := by
    intro x hx
    have h := hJN (show (x : G) ∈ J from hx)
    exact ⟨Subgroup.mem_normalizer_iff.mpr (fun y => Subgroup.mem_normalizer_iff.mp h.1 (y : G)),
      fun y hy => h.2 (eH y) hy⟩
  have hI' : characterSelfIntertwining ζ' ⊆ (J' : Set U) := by
    intro x hx
    exact hI (x : G) x.2 (fun y hy => hx (eH.symm y) hy)
  have hsep' : ∀ k ∈ J', k ∉ H' → ∃ j ∈ J', ∃ h : ⁅j, k⁆ ∈ H', ζ' ⟨_, h⟩ ≠ 1 := by
    intro k hk hnot
    obtain ⟨j, hj, h, hz⟩ := hsep (k : G) hk hnot
    exact ⟨⟨j, hJU hj⟩, hj, h, hz⟩
  obtain ⟨w, hw, hwχ⟩ := characterPropagation_of_finiteIndex_normal (ρ.comp U.subtype)
    H' J' K' (D.subgroupOf U) (Subgroup.subgroupOf_mono U hDH) ζ' χ'
    (fun d => hD ⟨(d : U), d.2⟩) hJN' hI' hsep'
    (fun k hk => hmatch (eK k) hk) hv (fun h => hvζ (eH h))
  exact ⟨w, hw, fun k => hwχ (eK.symm k)⟩

set_option maxHeartbeats 1500000 in
theorem positiveDepthCharacterPropagation_of_finiteIndex : PositiveDepthCharacterPropagationStatement.{uF, uπ} := by
  intro F _ _ _ _ n ψF hψ S hS q j hj θ hθ c π _ hπ K hKU χ hmatch
  classical
  let V := Fin n → F
  let G := (Module.End F V)ˣ
  let L := S.chain
  let m := j + 1
  have hm : 1 ≤ m := Nat.succ_pos j
  have hr : 0 ≤ S.r := by omega
  let S₀ := S.atDepthZero (hr.trans_lt S.r_lt_n)
  let q₀ := q.atDepthZero hr
  have hS₀ := Stratum.isSimple_atDepthZero hS hr
  have hmn : (m : ℤ) < S₀.n := by
    have hlt := S.r_lt_n
    change (m : ℤ) < S.n
    dsimp [m]
    omega
  have hmc : ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth L S.b := by
    have he : (m : ℤ) = S.r := by dsimp [m]; omega
    rw [he]
    exact simpleCriticalDepth_gt_of_criticalExponent_lt hS.2
  let H := simpleHGroup L S.n S.b q.tail m
  let Hnext := simpleHGroup L S.n S.b q.tail (m + 1)
  let J := simpleJGroup L S.n S.b q.tail m
  let U := L.unitFiltration m
  let ζ := traceTwistedCharacter ψF hψ S q j θ c
  have hHU : H ≤ U := simpleHGroup_le_unitFiltration _ _ _ _ _
  have hJU : J ≤ U := simpleJGroup_le_unitFiltration _ _ _ _ _
  have hnextU : Hnext ≤ L.unitFiltration (m + 1) := simpleHGroup_le_unitFiltration _ _ _ _ _
  have hnextH : Hnext ≤ H := simpleHGroup_antitone _ _ _ _ (Nat.le_succ m)
  have hζθ (g : H) (hg : (g : G) ∈ L.unitFiltration (m + 1)) : ζ g = θ g := by
    change traceTwistedCharacter ψF hψ S q j θ c g = θ g
    rw [traceTwistedCharacter, MonoidHom.mul_apply, MonoidHom.comp_apply,
      filtrationTraceCharacter_eq_one L ψF hψ (Nat.succ_pos j) c.2 _ hg, mul_one]
  let θnext := θ.comp (Subgroup.inclusion hnextH)
  have hθnext := simpleCharacters_restrict_forward ψF S₀ rfl hS₀ q₀ (Nat.le_succ j) hmn hmc hθ
  have hI : ∀ g ∈ U, g ∈ characterSelfIntertwining ζ → g ∈ J := by
    intro g hg hgζ
    have hgθ : g ∈ characterSelfIntertwining θnext :=
      characterSelfIntertwining_subset_of_agrees hnextH ζ θnext
        (fun a => hζθ ⟨a, hnextH a.2⟩ (hnextU a.2)) hgζ
    exact positiveDepthIntertwining F V ψF hψ S₀ rfl hS₀ q₀ m hm hmn hmc θnext hθnext g hg hgθ
  have hjn : (j : ℤ) < S₀.n := by dsimp [m] at hmn; omega
  have hjc : ((j : ℤ) : WithTop ℤ) < simpleCriticalDepth L S.b :=
    (WithTop.coe_le_coe.mpr (by dsimp [m]; omega)).trans_lt hmc
  have hJθ := simpleJ_le_characterNormalizerSubgroup ψF hψ S₀ rfl hS₀ q₀ j hjn hjc hθ
  have hζval (g : H) : (ζ g : ℂ) =
      (θ g : ℂ) * elementCharacter (traceCharacter ψF) (c : Module.End F V) (g : G) := by
    simp only [ζ, traceTwistedCharacter, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply,
      filtrationTraceCharacter_apply]
    rfl
  have hJN : J ≤ characterNormalizerSubgroup ζ := by
    intro x hx
    have hxθ := hJθ (simpleJGroup_antitone L S.n S.b q.tail (Nat.zero_le m) hx)
    refine ⟨hxθ.1, fun y hy => ?_⟩
    apply Units.ext
    rw [hζval, hζval]
    exact congrArg₂ (· * ·) (congrArg (fun a : ℂˣ => (a : ℂ)) (hxθ.2 y hy))
      (elementCharacter_conj_eq_of_depth L ψF hψ c.2 hm (by omega) (hJU hx) (hHU y.2))
  let D := H.comap J.subtype
  obtain ⟨_, hD, B, hB, _, hnd⟩ := simpleCharacterPairing F V ψF hψ S₀ rfl hS₀ q₀ j hmn.le hmc.le θ hθ
  let : D.Normal := hD
  have hcomm := (simpleStratumGroupProperties F V S₀ rfl hS₀ q₀).2.2.2.2 m m hm hm
  have hsep : ∀ x ∈ J, x ∉ H → ∃ y ∈ J, ∃ h : ⁅y, x⁆ ∈ H, ζ ⟨_, h⟩ ≠ 1 := by
    intro g hg hgH
    let x : J := ⟨g, hg⟩
    have hx : QuotientGroup.mk' D x ≠ 1 := fun he => hgH ((QuotientGroup.eq_one_iff x).mp he)
    obtain ⟨z, hz⟩ : ∃ z : J ⧸ D, B (QuotientGroup.mk' D x) z ≠ 1 := by
      by_contra! he
      exact hx (hnd _ he)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective D z
    obtain ⟨ht, hval⟩ := hB x y
    let t : H := ⟨_, ht⟩
    have htNext : (t : G) ∈ Hnext := simpleHGroup_antitone L S.n S.b q.tail (by omega)
      (hcomm (Subgroup.commutator_mem_commutator x.2 y.2))
    have htζ : ζ t ≠ 1 := by
      rw [hζθ t (hnextU htNext)]
      intro he
      exact hz (hval.trans he)
    have hinv : ⁅(y : G), g⁆ = (t : G)⁻¹ := by
      change ⁅(y : G), g⁆ = ⁅g, (y : G)⁆⁻¹
      rw [commutatorElement_def, commutatorElement_def]
      group
    let ht' : ⁅(y : G), g⁆ ∈ H := hinv.symm ▸ H.inv_mem ht
    refine ⟨y, y.2, ht', ?_⟩
    rw [show (⟨_, ht'⟩ : H) = t⁻¹ from Subtype.ext hinv, map_inv]
    simpa using htζ
  obtain ⟨d, _, hdeep⟩ := simpleCharacter_trivial_on_deep_units L S.n hψ S.b q.tail j hθ
  let b := max d (m + 1)
  let N := L.unitFiltration b
  have hb : 1 ≤ b := (Nat.succ_le_succ (Nat.zero_le m)).trans (le_max_right _ _)
  have hNHζ (g : G) (hg : g ∈ N) : ∃ hgH : g ∈ H, ζ ⟨g, hgH⟩ = 1 := by
    obtain ⟨hgH, hθg⟩ := hdeep g (L.unitFiltration_antitone (le_max_left _ _) hg)
    refine ⟨hgH, ?_⟩
    rw [hζθ ⟨g, hgH⟩ (L.unitFiltration_antitone (le_max_right _ _) hg)]
    exact hθg
  have hNH : N ≤ H := fun g hg => (hNHζ g hg).1
  let : (N.subgroupOf U).Normal := unitFiltration_subgroupOf_normal L
    (L.unitFiltration_antitone (Nat.zero_le m)) b
  have hbIndex : (N.subgroupOf (L.unitFiltration 1)).FiniteIndex := by
    change ((L.unitFiltration b).subgroupOf (L.unitFiltration 1)).FiniteIndex
    rw [show b = (b - 1) + 1 by omega]
    exact L.unitFiltration_finiteIndex_in_one (b - 1)
  let : N.IsFiniteRelIndex (L.unitFiltration 1) :=
    (Subgroup.isFiniteRelIndex_iff_finiteIndex).2 hbIndex
  let : N.IsFiniteRelIndex U := Subgroup.isFiniteRelIndex_of_le_right N (L.unitFiltration_antitone hm)
  let : (N.subgroupOf U).FiniteIndex := (Subgroup.isFiniteRelIndex_iff_finiteIndex).1 inferInstance
  obtain ⟨v, hv, hvζ⟩ := hπ
  let ρ : Representation ℂ G π := π.representation.comp Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom
  exact characterPropagation_in_subgroup ρ U H J K N hHU hJU hKU hNH ζ χ
    (fun g => (hNHζ g g.2).2) hJN hI hsep hmatch hv hvζ

end Langlands.BushnellKutzko
