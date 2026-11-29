import Langlands.BushnellKutzko.HeisenbergRepresentation
import Langlands.BushnellKutzko.HeisenbergCharacterLocalData
import Langlands.BushnellKutzko.NormalizerProof
import Langlands.BushnellKutzko.InducedRepresentationComparison
import Langlands.BushnellKutzko.FiniteIndexKernelSemisimplicity

/-! # Characters contained in a Heisenberg representation -/

noncomputable section

open ValuativeRel Representation
open scoped MonoidAlgebra

namespace Langlands.BushnellKutzko

universe uF uV uW uΓ uX

section Eigenvector

variable {Γ : Type uΓ} [Group Γ] {X : Type uX} [AddCommGroup X] [Module ℂ X]

/-- In a semisimple representation, a nonzero linear form transforming by a character is
nonzero on an eigenvector for that character. -/
theorem exists_eigenvector_of_functional (ρ : Representation ℂ Γ X)
    (hss : ρ.IsSemisimpleRepresentation) (χ : Γ →* ℂˣ) (ℓ : X →ₗ[ℂ] ℂ)
    (hℓ : ∀ g x, ℓ (ρ g x) = (χ g : ℂ) * ℓ x) (h0 : ℓ ≠ 0) :
    ∃ x, ℓ x ≠ 0 ∧ ∀ g, ρ g x = (χ g : ℂ) • x := by
  let := hss
  let K : Subrepresentation ρ := ⟨LinearMap.ker ℓ, fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hℓ, hv, mul_zero]⟩
  obtain ⟨C, hC⟩ := exists_isCompl K
  have hC' : IsCompl K.toSubmodule C.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hC.disjoint)),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule
        (codisjoint_iff.mp hC.codisjoint))⟩
  obtain ⟨x, hxC, hx⟩ : ∃ x ∈ C.toSubmodule, ℓ x ≠ 0 := by
    by_contra! h
    apply h0
    apply LinearMap.ext
    intro v
    have hv : v ∈ K.toSubmodule ⊔ C.toSubmodule := by
      rw [hC'.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    have ha' : ℓ a = 0 := ha
    rw [map_add, ha', h c hc, add_zero, LinearMap.zero_apply]
  refine ⟨x, hx, fun g => ?_⟩
  have hmem : ρ g x - (χ g : ℂ) • x ∈ K.toSubmodule ⊓ C.toSubmodule := by
    refine ⟨?_, C.toSubmodule.sub_mem (C.apply_mem_toSubmodule g hxC)
      (C.toSubmodule.smul_mem _ hxC)⟩
    change ℓ (ρ g x - (χ g : ℂ) • x) = 0
    rw [map_sub, map_smul, hℓ, smul_eq_mul, sub_self]
  rw [hC'.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

end Eigenvector

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  {ψF : AddChar F ℂ}

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- A deep unit group is normal in the level-one group `J¹` of the same chain. -/
theorem unitFiltration_subgroupOf_simpleJGroup_normal (L : LatticeChain 𝒪[F] F V) (n : ℤ)
    (β : A) (tail : List A) (k : ℕ) :
    ((L.unitFiltration k).subgroupOf (simpleJGroup L n β tail 1)).Normal := by
  have hnorm := normalizer F V L
  constructor
  intro a ha g
  have hgstab : (g : G) ∈ L.stabilizer :=
    (hnorm.1 0).1 (L.unitFiltration_antitone (Nat.zero_le 1)
      (simpleJGroup_le_unitFiltration L n β tail 1 g.2))
  have hgN : (g : G) ∈ Subgroup.normalizer (L.unitFiltration k : Set G) := by
    rw [hnorm.2.2.1 k]
    exact hgstab
  rw [Subgroup.mem_subgroupOf] at ha ⊢
  exact (Subgroup.mem_normalizer_iff.mp hgN (a : G)).mp ha

/-- The intersection of `J¹` with `U^k(𝔄)` for `k ≥ 1` has finite index in `J¹`. -/
theorem unitFiltration_subgroupOf_simpleJGroup_finiteIndex (L : LatticeChain 𝒪[F] F V) (n : ℤ)
    (β : A) (tail : List A) {k : ℕ} (hk : 1 ≤ k) :
    ((L.unitFiltration k).subgroupOf (simpleJGroup L n β tail 1)).FiniteIndex := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let := L.unitFiltration_finiteIndex_in_one k'
  have hJU : simpleJGroup L n β tail 1 ≤ L.unitFiltration 1 :=
    simpleJGroup_le_unitFiltration L n β tail 1
  rw [← Subgroup.comap_inclusion_subgroupOf hJU]
  infer_instance

/-- The intersection of `H¹` with `U^k(𝔄)` for `k ≥ 1` has finite index in `H¹`. -/
theorem unitFiltration_subgroupOf_simpleHGroup_finiteIndex (L : LatticeChain 𝒪[F] F V) (n : ℤ)
    (β : A) (tail : List A) {k : ℕ} (hk : 1 ≤ k) :
    ((L.unitFiltration k).subgroupOf (simpleHGroup L n β tail 1)).FiniteIndex := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let := L.unitFiltration_finiteIndex_in_one k'
  have hHU : simpleHGroup L n β tail 1 ≤ L.unitFiltration 1 :=
    (simpleHGroup_le_simpleJGroup L n β tail 1).trans (simpleJGroup_le_unitFiltration L n β tail 1)
  rw [← Subgroup.comap_inclusion_subgroupOf hHU]
  infer_instance

section Generic

variable {Γ : Type uΓ} [Group Γ] {X : Type uX} [AddCommGroup X] [Module ℂ X]

/-- Two characters agreeing on the intersection of their domains intertwine at the identity. -/
theorem intertwines_characterRepresentation_one {Q P : Subgroup Γ} (α : Q →* ℂˣ)
    (χ : P →* ℂˣ) (hαχ : ∀ (q : Q) (hq : (q : Γ) ∈ P), α q = χ ⟨q, hq⟩) :
    Intertwines (characterRepresentation α) (characterRepresentation χ) (1 : Γ) := by
  refine ⟨⟨LinearMap.id, fun h => ?_⟩, fun h0 => ?_⟩
  · apply LinearMap.ext
    intro c
    change (α (intertwiningDomainConj Q P 1 h) : ℂ) • c =
      (χ (intertwiningDomainIncl Q P 1 h) : ℂ) • c
    have hval : ((intertwiningDomainConj Q P 1 h : Q) : Γ) = (h : Γ) := by
      rw [coe_intertwiningDomainConj]
      group
    rw [hαχ _ (hval ▸ h.2.2)]
    congr 3
    exact Subtype.ext hval
  · have h1 := congrArg (fun f : intertwiningSpace (characterRepresentation α)
      (characterRepresentation χ) (1 : Γ) => f (1 : ℂ)) h0
    simp at h1

/-- A nonzero map from a character `α` of a subgroup `Q` into the restriction of a representation
equivalent to `η` gives a nonzero `α`-eigenvector of `η`. -/
theorem exists_eigenvector_of_equiv {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ Γ Y} (η : Representation ℂ Γ X) (e : ρ.Equiv η) {Q : Subgroup Γ}
    (α : Q →* ℂˣ) (g : (characterRepresentation α).IntertwiningMap (ρ.comp Q.subtype))
    (hg : g ≠ 0) : ∃ x : X, x ≠ 0 ∧ ∀ q : Q, η q x = (α q : ℂ) • x := by
  have hg1 : g 1 ≠ 0 := by
    intro h
    apply hg
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change g c = 0
    rw [show c = c • (1 : ℂ) by simp, map_smul, h, smul_zero]
  refine ⟨e (g 1), fun h => hg1 (e.injective (h.trans (map_zero e).symm)), fun q => ?_⟩
  have hgx := Representation.IntertwiningMap.isIntertwining _ _ g q 1
  have hchar : characterRepresentation α q (1 : ℂ) = (α q : ℂ) • (1 : ℂ) := rfl
  rw [hchar, map_smul] at hgx
  have hex := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (q : Γ) (g 1)
  change e (ρ q (g 1)) = η q (e (g 1)) at hex
  change (α q : ℂ) • g 1 = ρ q (g 1) at hgx
  rw [← hgx, map_smul] at hex
  exact hex.symm

/-- A nonzero eigenvector for a character gives a nonzero map from that character. -/
theorem exists_intertwiningMap_of_eigenvector {Q : Subgroup Γ} (ρ : Representation ℂ Q X)
    (χ : Q →* ℂˣ) {x : X} (hx : x ≠ 0) (heig : ∀ q, ρ q x = (χ q : ℂ) • x) :
    ∃ f : (characterRepresentation χ).IntertwiningMap ρ, f ≠ 0 := by
  refine ⟨⟨LinearMap.toSpanSingleton ℂ X x, fun q => ?_⟩, fun hf => hx ?_⟩
  · apply LinearMap.ext
    intro c
    change ((χ q : ℂ) • c) • x = ρ q (c • x)
    rw [map_smul, heig, smul_smul, smul_eq_mul, mul_comm]
  · have h1 := congrArg (fun f : (characterRepresentation χ).IntertwiningMap ρ =>
      f.toLinearMap 1) hf
    change (1 : ℂ) • x = 0 at h1
    rwa [one_smul] at h1

end Generic

section Containment

set_option maxHeartbeats 8000000 in
/-- Suppose `H¹` has finite index in `J¹` and the character `θ` is trivial on a deep unit group
contained in `H¹`. Every irreducible summand of the coinduction of `θ` from `H¹` to `J¹` is a
Heisenberg representation over `θ`. -/
theorem isHeisenbergRepresentation_of_coind_summand (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A) {θ : simpleHGroup L n β tail 1 →* ℂˣ} {k : ℕ} (hk : 1 ≤ k)
    (hdeep : ∀ g ∈ L.unitFiltration k, ∃ hg : g ∈ simpleHGroup L n β tail 1, θ ⟨g, hg⟩ = 1)
    [((simpleHGroup L n β tail 1).subgroupOf (simpleJGroup L n β tail 1)).FiniteIndex]
    (S : Subrepresentation (coind ((simpleHGroup L n β tail 1).subgroupOf
      (simpleJGroup L n β tail 1)).subtype (characterRepresentation (θ.comp
        (Subgroup.subgroupOfEquivOfLe (simpleHGroup_le_simpleJGroup L n β tail 1)).toMonoidHom))))
    (hS : Representation.IsIrreducible (V := S.toSubmodule) S.toRepresentation) :
    IsHeisenbergRepresentation (W := S.toSubmodule) L n β tail θ S.toRepresentation := by
  classical
  have hHJ : simpleHGroup L n β tail 1 ≤ simpleJGroup L n β tail 1 :=
    simpleHGroup_le_simpleJGroup L n β tail 1
  let P : Subgroup (simpleJGroup L n β tail 1) :=
    (simpleHGroup L n β tail 1).subgroupOf (simpleJGroup L n β tail 1)
  let N : Subgroup (simpleJGroup L n β tail 1) :=
    (L.unitFiltration k).subgroupOf (simpleJGroup L n β tail 1)
  let : N.Normal := unitFiltration_subgroupOf_simpleJGroup_normal L n β tail k
  let eP : P ≃* simpleHGroup L n β tail 1 := Subgroup.subgroupOfEquivOfLe hHJ
  let σ : Representation ℂ P ℂ := characterRepresentation (θ.comp eP.toMonoidHom)
  let M := coind P.subtype σ
  have hNP : N ≤ P := fun g hg => (hdeep g hg).1
  have hMN : ∀ g ∈ N, M g = 1 := by
    intro g hg
    refine coind_eq_one_of_normal σ (fun x hx => ⟨hNP hx, ?_⟩) hg
    obtain ⟨hx', h1⟩ := hdeep (x : G) hx
    have he : eP ⟨x, hNP hx⟩ = ⟨(x : G), hx'⟩ := rfl
    apply LinearMap.ext
    intro c
    change (θ (eP ⟨x, hNP hx⟩) : ℂ) • c = c
    rw [he, h1, Units.val_one, one_smul]
  let : FiniteDimensional ℂ (coindV P.subtype σ) := finiteDimensional_coind_of_finiteIndex σ
  have hSrep : ∀ x : simpleJGroup L n β tail 1, M x = 1 → S.toRepresentation x = 1 := by
    intro x hx1
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change M x v.1 = v.1
    rw [hx1]
    rfl
  refine ⟨inferInstance, ⟨L, k, fun x hx => hSrep x (hMN x hx)⟩, hS, ?_⟩
  let ρH : Representation ℂ (simpleHGroup L n β tail 1) S.toSubmodule :=
    S.toRepresentation.comp (Subgroup.inclusion hHJ)
  let NH : Subgroup (simpleHGroup L n β tail 1) :=
    (L.unitFiltration k).subgroupOf (simpleHGroup L n β tail 1)
  let : NH.FiniteIndex := unitFiltration_subgroupOf_simpleHGroup_finiteIndex L n β tail hk
  have hss : Representation.IsSemisimpleRepresentation (V := S.toSubmodule) ρH :=
    isSemisimpleRepresentation_of_trivial_on_finiteIndex (Γ := simpleHGroup L n β tail 1)
      (W := S.toSubmodule) ρH NH (fun h hh => hSrep (Subgroup.inclusion hHJ h) (hMN _ hh))
  let ℓ : S.toSubmodule →ₗ[ℂ] ℂ :=
    (LinearMap.proj (1 : simpleJGroup L n β tail 1)).comp
      ((coindV P.subtype σ).subtype ∘ₗ S.toSubmodule.subtype)
  have hℓ : ∀ h v, ℓ (ρH h v) = (θ h : ℂ) * ℓ v := by
    intro h v
    change (v : coindV P.subtype σ).1 (1 * Subgroup.inclusion hHJ h) =
      (θ h : ℂ) * (v : coindV P.subtype σ).1 1
    have hv := (v : coindV P.subtype σ).2 ⟨Subgroup.inclusion hHJ h, h.2⟩ 1
    rw [one_mul]
    rw [mul_one] at hv
    exact hv
  have h0 : ℓ ≠ 0 := by
    obtain ⟨v, hv⟩ := Langlands.FiniteIndexRestriction.exists_ne_zero (V := S.toSubmodule)
      S.toRepresentation hS
    have hv' : (v : coindV P.subtype σ).1 ≠ 0 := fun h => hv (Subtype.ext (Subtype.ext h))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv'
    intro hzero
    apply hj
    have := congrArg (fun m => m (S.toRepresentation j v)) hzero
    change (v : coindV P.subtype σ).1 (1 * j) = 0 at this
    rw [one_mul] at this
    exact this
  obtain ⟨w, hw, hweig⟩ := exists_eigenvector_of_functional (X := S.toSubmodule) ρH hss θ ℓ hℓ h0
  exact exists_intertwiningMap_of_eigenvector (X := S.toSubmodule) ρH θ
    (fun h => hw (by rw [h, map_zero])) hweig

set_option maxHeartbeats 1000000 in
/-- Let `η` be a representation of `J¹(β, 𝔄)` over a simple character `θ`, and assume that
Heisenberg representations over `θ` are unique up to equivalence. A character `α` of a subgroup
`K ≤ J¹` that agrees with `θ` on `K ∩ H¹` has a nonzero eigenvector in `η`.

The character of `K` occurs in the coinduction of `θ` from `H¹` to `J¹`, every irreducible
summand of which is a Heisenberg representation over `θ`. -/
theorem exists_heisenberg_eigenvector_of_agree (hψ : IsBKAdditiveCharacter ψF)
    (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A)
    {θ : simpleHGroup L n β tail 1 →* ℂˣ} (hθ : θ ∈ simpleCharacters ψF L n β tail 0)
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (η : Representation ℂ (simpleJGroup L n β tail 1) W)
    (huniq : ∀ (W' : Type uV) [AddCommGroup W'] [Module ℂ W']
      (ρ : Representation ℂ (simpleJGroup L n β tail 1) W'),
        IsHeisenbergRepresentation L n β tail θ ρ → Nonempty (ρ.Equiv η))
    {K : Subgroup G} (hK : K ≤ simpleJGroup L n β tail 1) (α : K →* ℂˣ)
    (hα : ∀ (k : K) (hk : (k : G) ∈ simpleHGroup L n β tail 1), α k = θ ⟨k, hk⟩) :
    ∃ w : W, w ≠ 0 ∧ ∀ k : K, η (Subgroup.inclusion hK k) w = (α k : ℂ) • w := by
  classical
  have hHJ : simpleHGroup L n β tail 1 ≤ simpleJGroup L n β tail 1 :=
    simpleHGroup_le_simpleJGroup L n β tail 1
  obtain ⟨k, hk, hdeep⟩ := simpleCharacter_trivial_on_deep_units L n hψ β tail 0 hθ
  let P : Subgroup (simpleJGroup L n β tail 1) :=
    (simpleHGroup L n β tail 1).subgroupOf (simpleJGroup L n β tail 1)
  let N : Subgroup (simpleJGroup L n β tail 1) :=
    (L.unitFiltration k).subgroupOf (simpleJGroup L n β tail 1)
  let : N.Normal := unitFiltration_subgroupOf_simpleJGroup_normal L n β tail k
  let : N.FiniteIndex := unitFiltration_subgroupOf_simpleJGroup_finiteIndex L n β tail hk
  have hNP : N ≤ P := fun g hg => (hdeep g hg).1
  let : P.FiniteIndex := Subgroup.finiteIndex_of_le hNP
  let eP : P ≃* simpleHGroup L n β tail 1 := Subgroup.subgroupOfEquivOfLe hHJ
  let θP : P →* ℂˣ := θ.comp eP.toMonoidHom
  let σ : Representation ℂ P ℂ := characterRepresentation θP
  let M := coind P.subtype σ
  have hMN : ∀ g ∈ N, M g = 1 := by
    intro g hg
    refine coind_eq_one_of_normal σ (fun x hx => ⟨hNP hx, ?_⟩) hg
    obtain ⟨hx', h1⟩ := hdeep (x : G) hx
    have he : eP ⟨x, hNP hx⟩ = ⟨(x : G), hx'⟩ := rfl
    apply LinearMap.ext
    intro c
    change (θ (eP ⟨x, hNP hx⟩) : ℂ) • c = c
    rw [he, h1, Units.val_one, one_smul]
  let Q : Subgroup (simpleJGroup L n β tail 1) := K.subgroupOf (simpleJGroup L n β tail 1)
  let eQ : Q ≃* K := Subgroup.subgroupOfEquivOfLe hK
  let αQ : Q →* ℂˣ := α.comp eQ.toMonoidHom
  have hint : Intertwines (characterRepresentation αQ) σ (1 : simpleJGroup L n β tail 1) := by
    refine intertwines_characterRepresentation_one αQ θP fun q hq => ?_
    have hkH : ((eQ q : K) : G) ∈ simpleHGroup L n β tail 1 := hq
    exact hα (eQ q) hkH
  obtain ⟨F₀, hF₀⟩ :=
    exists_intertwiner_to_coind_of_intertwines (characterRepresentation αQ) σ hint
  let : IsSemisimpleModule ℂ[simpleJGroup L n β tail 1] M.asModule :=
    isSemisimpleModule_of_trivial_on_finiteIndex M N hMN
  obtain ⟨S, hS, -, -, g, hg⟩ :=
    exists_simple_summand_receiving_intertwiner M (characterRepresentation αQ) F₀ hF₀
  have hHeis := isHeisenbergRepresentation_of_coind_summand L n β tail hk hdeep S hS
  obtain ⟨e⟩ := huniq S.toSubmodule S.toRepresentation hHeis
  obtain ⟨w, hw, hweig⟩ := exists_eigenvector_of_equiv (Y := S.toSubmodule) η e αQ g hg
  exact ⟨w, hw, fun x => hweig ⟨Subgroup.inclusion hK x, x.2⟩⟩

end Containment

end Langlands.BushnellKutzko
