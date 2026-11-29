import Langlands.BushnellKutzko.HeisenbergInducedExtension
import Langlands.BushnellKutzko.CoinductionMackeyIntertwining
import Langlands.BushnellKutzko.RelativeUnitDoubleCosetProof

/-! # The centralizer intertwines the extended Heisenberg representation (BK93 (5.1.19)) -/

noncomputable section

open ValuativeRel Representation
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW₁ uW₂

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  {ψF : AddChar F ℂ}

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

set_option maxHeartbeats 4000000 in
/-- **BK93 (5.1.19).** In the situation of `exists_heisenberg_extension_of_inducing`, let `κ` be a
representation of `U¹(𝔅₂) J¹₁` extending `η₁` whose coinduction to `U¹(𝔄₂)` is equivalent to the
coinduction of `η₂`. If the centralizer `B^×` intertwines `η₂` and the self-intertwining of `η₁`
lies in `J¹₁ B^× J¹₁`, then every element of `B^×` intertwines `κ`. -/
theorem centralizer_intertwines_heisenberg_extension (hψ : IsBKAdditiveCharacter ψF)
    (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b) (hs₂ : S₂.IsSimple)
    (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice)
    (hP : S₁.chain.endFiltration 1 ≤ S₂.chain.endFiltration 1)
    {θ₁ : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1 →* ℂˣ}
    {θ₂ : simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1 →* ℂˣ}
    (hθ₁ : θ₁ ∈ simpleCharacters ψF S₁.chain S₁.n S₁.b q₁.tail 0)
    (hθ₂ : θ₂ ∈ simpleCharacters ψF S₂.chain S₂.n S₂.b q₂.tail 0)
    {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (η₁ : Representation ℂ (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W₁)
    (η₂ : Representation ℂ (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) W₂)
    (hscalar₁ : ∀ h : simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1,
      η₁ (Subgroup.inclusion (simpleHGroup_le_simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) h) =
        (θ₁ h : ℂ) • LinearMap.id)
    (hscalar₂ : ∀ h : simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1,
      η₂ (Subgroup.inclusion (simpleHGroup_le_simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) h) =
        (θ₂ h : ℂ) • LinearMap.id)
    (hsupp₁ : representationSelfIntertwining η₁ ⊆
      ((simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set G) *
        (centralizerUnitGroup S₁.b : Set G)) * (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set G))
    (hsupp₂ : ∀ y ∈ centralizerUnitGroup S₂.b, Intertwines η₂ η₂ y)
    (κ : Representation ℂ ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔
        simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) W₁)
    (hκ : κ.comp (Subgroup.inclusion le_sup_right) = η₁)
    (hJ₂Γ : simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 ≤ S₂.chain.unitFiltration 1)
    (hAΓ : relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 ≤
      S₂.chain.unitFiltration 1)
    (hE : Nonempty ((coind ((simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).subgroupOf
        (S₂.chain.unitFiltration 1)).subtype (toAmbient hJ₂Γ η₂)).Equiv
      (coind ((relativeUnitFiltration S₂.chain S₁.b 1 ⊔
        simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).subgroupOf
          (S₂.chain.unitFiltration 1)).subtype (toAmbient hAΓ κ))))
    (x : G) (hx : x ∈ centralizerUnitGroup S₁.b) : Intertwines κ κ x := by
  classical
  obtain ⟨E⟩ := hE
  have hHJ₁ := simpleHGroup_le_simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
  have hΓ : S₁.chain.unitFiltration 1 ≤ S₂.chain.unitFiltration 1 :=
    LatticeChain.unitFiltration_le_of_endFiltration_le S₂.chain S₁.chain le_rfl hP
  have hJ₁Γ := (simpleJGroup_le_unitFiltration S₁.chain S₁.n S₁.b q₁.tail 1).trans hΓ
  obtain ⟨k₁, hk₁, hk₁H, hk₁triv⟩ := exists_unitFiltration_heisenberg_trivial hψ S₁.chain S₁.n
    S₁.b q₁.tail hθ₁ η₁ hscalar₁
  obtain ⟨k₂, hk₂, hk₂H, hk₂triv⟩ := exists_unitFiltration_heisenberg_trivial hψ S₂.chain S₂.n
    S₂.b q₂.tail hθ₂ η₂ hscalar₂
  obtain ⟨m, hm, hmk⟩ := LatticeChain.exists_unitFiltration_le S₁.chain S₂.chain hk₁
  have hmJ₁ : S₂.chain.unitFiltration m ≤ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 :=
    hmk.trans (hk₁H.trans hHJ₁)
  have hmA : S₂.chain.unitFiltration m ≤
      relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 :=
    hmJ₁.trans le_sup_right
  have hmΓ : (S₂.chain.unitFiltration m).relIndex (S₂.chain.unitFiltration 1) ≠ 0 :=
    S₂.chain.unitFiltration_relIndex_one_ne_zero hm
  have hk₂Γ : (S₂.chain.unitFiltration k₂).relIndex (S₂.chain.unitFiltration 1) ≠ 0 :=
    S₂.chain.unitFiltration_relIndex_one_ne_zero hk₂
  let : ((simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).subgroupOf
      (S₂.chain.unitFiltration 1)).FiniteIndex :=
    ⟨fun h0 => hk₂Γ (Subgroup.relIndex_eq_zero_of_le_left
      (hk₂H.trans (simpleHGroup_le_simpleJGroup _ _ _ _ 1)) h0)⟩
  let : ((relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).subgroupOf (S₂.chain.unitFiltration 1)).FiniteIndex :=
    ⟨fun h0 => hmΓ (Subgroup.relIndex_eq_zero_of_le_left hmA h0)⟩
  have hη₂T : TrivialOnFiniteIndex η₂ :=
    ⟨(S₂.chain.unitFiltration k₂).subgroupOf (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1),
      unitFiltration_subgroupOf_simpleJGroup_finiteIndex S₂.chain S₂.n S₂.b q₂.tail hk₂,
      fun g hg => hk₂triv g hg⟩
  have hκT : TrivialOnFiniteIndex κ := by
    refine ⟨(S₂.chain.unitFiltration m).subgroupOf
      (relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1),
      ⟨?_⟩, fun g hg => ?_⟩
    · have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hmA hAΓ
      intro h0
      apply hmΓ
      change (S₂.chain.unitFiltration m).relIndex
        (relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) = 0
        at h0
      rw [← hmul, h0, zero_mul]
    · have hgJ : (g : G) ∈ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 := hmJ₁ hg
      have h1 := congrArg (fun r => r ⟨(g : G), hgJ⟩) hκ
      change κ g = η₁ ⟨(g : G), hgJ⟩ at h1
      rw [h1]
      exact hk₁triv _ (hmk hg)
  have hx₂ : x ∈ centralizerUnitGroup S₂.b := by rw [hb]; exact hx
  have h2 := (intertwines_coind_coind_iff hJ₂Γ hJ₂Γ η₂ η₂ hη₂T hη₂T x).mpr
    ⟨1, one_mem _, 1, one_mem _, by simpa only [one_mul, mul_one] using hsupp₂ x hx₂⟩
  have h3 := h2.of_equiv E E
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, h4⟩ := (intertwines_coind_coind_iff hAΓ hAΓ κ κ hκT hκT x).mp h3
  have h5 := h4.restrict (le_sup_right : simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 ≤ _)
    (le_sup_right : simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 ≤ _)
  rw [hκ] at h5
  obtain ⟨y, hy, j₂, hj₂, hyj⟩ := Set.mem_mul.mp (hsupp₁ h5)
  obtain ⟨j₁, hj₁, c, hc, rfl⟩ := Set.mem_mul.mp hy
  -- `c` is in the centralizer and in `U¹(𝔄₂) x U¹(𝔄₂)`
  have hcU : c ∈ ((S₂.chain.unitFiltration 1 : Set G) * {x}) * (S₂.chain.unitFiltration 1 : Set G) :=
    by
    refine Set.mem_mul.mpr ⟨j₁⁻¹ * γ₁ * x, Set.mem_mul.mpr ⟨j₁⁻¹ * γ₁,
      mul_mem (inv_mem (hJ₁Γ hj₁)) hγ₁, x, rfl, rfl⟩, γ₂ * j₂⁻¹,
        mul_mem hγ₂ (inv_mem (hJ₁Γ hj₂)), ?_⟩
    have he : c = j₁⁻¹ * (j₁ * c * j₂) * j₂⁻¹ := by group
    rw [he, hyj]
    group
  have hc₂ : c ∈ centralizerUnitGroup S₂.b := by rw [hb]; exact hc
  have hdc : (((S₂.chain.unitFiltration 1 : Set G) * {x}) *
      (S₂.chain.unitFiltration 1 : Set G)) ∩ (centralizerUnitGroup S₂.b : Set G) =
      ((relativeUnitFiltration S₂.chain S₂.b 1 : Set G) * {x}) *
        (relativeUnitFiltration S₂.chain S₂.b 1 : Set G) :=
    relativeUnitDoubleCoset F V S₂.chain S₂.b hs₂.1.1.fst hs₂.1.1.snd 1 le_rfl x hx₂
  have hcmem : c ∈ ((relativeUnitFiltration S₂.chain S₂.b 1 : Set G) * {x}) *
      (relativeUnitFiltration S₂.chain S₂.b 1 : Set G) := by
    rw [← hdc]
    exact ⟨hcU, hc₂⟩
  rw [hb] at hcmem
  obtain ⟨z, hz, v, hv, hzv⟩ := Set.mem_mul.mp hcmem
  obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_mul.mp hz
  rw [Set.mem_singleton_iff] at hw
  have hw' := hw.symm
  subst hw'
  let k₁' : ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) :=
    ⟨u⁻¹ * j₁⁻¹, mul_mem (Subgroup.mem_sup_left (inv_mem hu))
      (Subgroup.mem_sup_right (inv_mem hj₁))⟩
  let k₂' : ↥(relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) :=
    ⟨j₂⁻¹ * v⁻¹, mul_mem (Subgroup.mem_sup_right (inv_mem hj₂))
      (Subgroup.mem_sup_left (inv_mem hv))⟩
  have hxe : x = (k₁' : G) * (γ₁ * x * γ₂) * k₂' := by
    change x = u⁻¹ * j₁⁻¹ * (γ₁ * x * γ₂) * (j₂⁻¹ * v⁻¹)
    rw [← hyj, ← hzv]
    group
  rw [hxe]
  exact h4.mul_mul k₁' k₂'

end Langlands.BushnellKutzko
