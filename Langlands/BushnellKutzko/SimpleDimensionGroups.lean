import Langlands.BushnellKutzko.SimpleDimensionComparison
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.RadicalFiltrationProof

/-! # Unit-group indices and the dimension comparison of BK93 (5.1.2) -/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uA uF uV

section GroupIndex

variable {Γ : Type*} [Group Γ]

/-- The generalized group index `(K₁ : K₂) = [K₁ : K₁ ∩ K₂] / [K₂ : K₁ ∩ K₂]` of BK93,
printed p. 158. -/
def groupIndexRatio (K₁ K₂ : Subgroup Γ) : ℚ := (K₂.relIndex K₁ : ℚ) / (K₁.relIndex K₂ : ℚ)

end GroupIndex

section Units

variable {A : Type uA} [Ring A]

/-- Let `D` be an additive subgroup stable under left multiplication by the unit subgroup `J`.
If every `1 + d` with `d ∈ D` is the value of a unit of `J`, those units form a subgroup. -/
def subOneSubgroup (J : Subgroup Aˣ) (D : AddSubgroup A)
    (hDJ : ∀ d ∈ D, ∃ g ∈ J, (g : A) = 1 + d)
    (hD : ∀ g ∈ J, ∀ d ∈ D, (g : A) * d ∈ D) : Subgroup Aˣ where
  carrier := {g | (g : A) - 1 ∈ D}
  one_mem' := by simp [D.zero_mem]
  mul_mem' {g h} hg hh := by
    obtain ⟨g', hg', hgv⟩ := hDJ _ hg
    have hgg : g = g' := Units.ext (by rw [hgv]; abel)
    change (g : A) - 1 ∈ D at hg
    change (h : A) - 1 ∈ D at hh
    change ((g * h : Aˣ) : A) - 1 ∈ D
    have : ((g * h : Aˣ) : A) - 1 = ((g : A) - 1) + (g : A) * ((h : A) - 1) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [this]
    exact D.add_mem hg (hgg ▸ hD g' hg' _ hh)
  inv_mem' {g} hg := by
    obtain ⟨g', hg', hgv⟩ := hDJ _ hg
    have hgg : g = g' := Units.ext (by rw [hgv]; abel)
    change (g : A) - 1 ∈ D at hg
    change ((g⁻¹ : Aˣ) : A) - 1 ∈ D
    have : ((g⁻¹ : Aˣ) : A) - 1 = -(((g⁻¹ : Aˣ) : A) * ((g : A) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [this]
    exact D.neg_mem (hgg ▸ hD g'⁻¹ (J.inv_mem hg') _ (hgg ▸ hg))

theorem mem_subOneSubgroup {J : Subgroup Aˣ} {D : AddSubgroup A}
    {hDJ : ∀ d ∈ D, ∃ g ∈ J, (g : A) = 1 + d} {hD : ∀ g ∈ J, ∀ d ∈ D, (g : A) * d ∈ D}
    {g : Aˣ} : g ∈ subOneSubgroup J D hDJ hD ↔ (g : A) - 1 ∈ D := Iff.rfl

/-- Suppose `J` is cut out by `g - 1 ∈ P` and every element of `1 + P` is a unit.
For an additive subgroup `D` with `1 + D` in `J` and stable under left multiplication
by `J`, the index of `1 + D` in `J` is the additive index of `D` in `P`. -/
theorem relIndex_subOneSubgroup {J : Subgroup Aˣ} {P D : AddSubgroup A}
    (hJ : ∀ g : Aˣ, g ∈ J ↔ (g : A) - 1 ∈ P)
    (hunit : ∀ x ∈ P, ∃ g : Aˣ, (g : A) = 1 + x)
    (hDJ : ∀ d ∈ D, ∃ g ∈ J, (g : A) = 1 + d)
    (hD : ∀ g ∈ J, ∀ d ∈ D, (g : A) * d ∈ D) :
    (subOneSubgroup J D hDJ hD).relIndex J = D.relIndex P := by
  classical
  let N := subOneSubgroup J D hDJ hD
  let f : J → P ⧸ D.addSubgroupOf P := fun g =>
    QuotientAddGroup.mk ⟨((g : Aˣ) : A) - 1, (hJ g).mp g.2⟩
  have hstab (g : Aˣ) (hg : g ∈ J) (x : A) : x ∈ D ↔ (g : A) * x ∈ D := by
    refine ⟨hD g hg x, fun h => ?_⟩
    have := hD g⁻¹ (J.inv_mem hg) _ h
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  have hf (g h : J) : f g = f h ↔ (g⁻¹ * h : J) ∈ N.subgroupOf J := by
    simp only [f, QuotientAddGroup.eq, Subgroup.mem_subgroupOf]
    change -(((g : Aˣ) : A) - 1) + (((h : Aˣ) : A) - 1) ∈ D ↔ (((g⁻¹ * h : J) : Aˣ) : A) - 1 ∈ D
    have e₁ : -(((g : Aˣ) : A) - 1) + (((h : Aˣ) : A) - 1) = ((h : Aˣ) : A) - ((g : Aˣ) : A) := by
      abel
    have e₂ : (((g⁻¹ * h : J) : Aˣ) : A) - 1 =
        (((g : Aˣ)⁻¹ : Aˣ) : A) * (((h : Aˣ) : A) - ((g : Aˣ) : A)) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_sub, Units.inv_mul]
    rw [e₁, e₂, hstab _ (J.inv_mem g.2)]
  let F : J ⧸ N.subgroupOf J → P ⧸ D.addSubgroupOf P :=
    Quotient.lift f fun a b hab => (hf a b).mpr (QuotientGroup.leftRel_apply.mp hab)
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      exact QuotientGroup.eq.mpr ((hf a b).mp hxy)
    · intro z
      induction z using QuotientAddGroup.induction_on with | H x => ?_
      obtain ⟨g, hg⟩ := hunit x x.2
      have hgJ : g ∈ J := (hJ g).mpr (by rw [hg]; simp)
      refine ⟨QuotientGroup.mk ⟨g, hgJ⟩, ?_⟩
      show (QuotientAddGroup.mk ⟨(g : A) - 1, (hJ g).mp hgJ⟩ : P ⧸ D.addSubgroupOf P) =
        QuotientAddGroup.mk x
      congr 1
      apply Subtype.ext
      change (g : A) - 1 = x
      rw [hg]
      abel
  change Nat.card (J ⧸ N.subgroupOf J) = Nat.card (P ⧸ D.addSubgroupOf P)
  exact Nat.card_eq_of_bijective F hF

/-- Indices of unit subgroups cut out by additive conditions agree with the additive indices,
given a common deep additive subgroup stable under the larger group. -/
theorem relIndex_eq_of_sub_one_mem_of_finite_relIndex {J K : Subgroup Aˣ} {P Q D : AddSubgroup A}
    (hQP : Q ≤ P) (hDQ : D ≤ Q)
    (hJ : ∀ g : Aˣ, g ∈ J ↔ (g : A) - 1 ∈ P) (hK : ∀ g : Aˣ, g ∈ K ↔ (g : A) - 1 ∈ Q)
    (hunit : ∀ x ∈ P, ∃ g : Aˣ, (g : A) = 1 + x)
    (hD : ∀ g ∈ J, ∀ d ∈ D, (g : A) * d ∈ D) (hfin : D.relIndex Q ≠ 0) :
    K.relIndex J = Q.relIndex P := by
  have hKJ : K ≤ J := fun g hg => (hJ g).mpr (hQP ((hK g).mp hg))
  have hDJ : ∀ d ∈ D, ∃ g ∈ J, (g : A) = 1 + d := by
    intro d hd
    obtain ⟨g, hg⟩ := hunit d (hQP (hDQ hd))
    exact ⟨g, (hJ g).mpr (by rw [hg]; simpa using hQP (hDQ hd)), hg⟩
  have hDK : ∀ d ∈ D, ∃ g ∈ K, (g : A) = 1 + d := by
    intro d hd
    obtain ⟨g, hg⟩ := hunit d (hQP (hDQ hd))
    exact ⟨g, (hK g).mpr (by rw [hg]; simpa using hDQ hd), hg⟩
  have hDK' : ∀ g ∈ K, ∀ d ∈ D, (g : A) * d ∈ D := fun g hg => hD g (hKJ hg)
  have hNK : subOneSubgroup J D hDJ hD = subOneSubgroup K D hDK hDK' := rfl
  have h₁ := relIndex_subOneSubgroup hJ hunit hDJ hD
  have h₂ := relIndex_subOneSubgroup hK
    (fun x hx => hunit x (hQP hx)) hDK hDK'
  have hNle : subOneSubgroup J D hDJ hD ≤ K := fun g hg => (hK g).mpr (hDQ hg)
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hNle hKJ
  have hmul' := AddSubgroup.relIndex_mul_relIndex _ _ _ hDQ hQP
  rw [h₁, hNK, h₂] at hmul
  rw [← hmul'] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfin) hmul

end Units

section Chains

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A unit with `g - 1 ∈ 𝔓^m`, `m ≥ 1`, lies in `U^m(𝔄)`. -/
theorem LatticeChain.mem_unitFiltration_of_sub_one (L : LatticeChain 𝒪[F] F V) {m : ℕ}
    (hm : 1 ≤ m) {g : G} (hg : (g : A) - 1 ∈ L.endFiltration m) : g ∈ L.unitFiltration m := by
  obtain ⟨u, hu, huv⟩ := L.exists_mem_unitFiltration hm hg
  have : u = g := Units.ext (by rw [huv]; abel)
  exact this ▸ hu

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in a level-one group of a simple stratum, given its carrier formula. -/
theorem mem_simpleJGroup_one_iff (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A)
    (hcar : (simpleJGroup L n β tail 1 : Set G) = simpleJCarrier L n β tail 1) (g : G) :
    g ∈ simpleJGroup L n β tail 1 ↔ (g : A) - 1 ∈ simpleJLayer L n β tail 1 := by
  change g ∈ (simpleJGroup L n β tail 1 : Set G) ↔ _
  rw [hcar]
  constructor
  · rintro ⟨hU, hJ⟩
    exact ⟨sub_mem hJ (one_mem_simpleLattices L n β tail).2, hU.2.2⟩
  · rintro ⟨hJ, hP⟩
    refine ⟨L.mem_unitFiltration_of_sub_one le_rfl hP, ?_⟩
    have := add_mem hJ (one_mem_simpleLattices L n β tail).2
    rwa [sub_add_cancel] at this

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_simpleHGroup_one_iff (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A)
    (hcar : (simpleHGroup L n β tail 1 : Set G) = simpleHCarrier L n β tail 1) (g : G) :
    g ∈ simpleHGroup L n β tail 1 ↔ (g : A) - 1 ∈ simpleHLayer L n β tail 1 := by
  change g ∈ (simpleHGroup L n β tail 1 : Set G) ↔ _
  rw [hcar]
  constructor
  · rintro ⟨hU, hH⟩
    exact ⟨sub_mem hH (one_mem_simpleLattices L n β tail).1, hU.2.2⟩
  · rintro ⟨hH, hP⟩
    refine ⟨L.mem_unitFiltration_of_sub_one le_rfl hP, ?_⟩
    have := add_mem hH (one_mem_simpleLattices L n β tail).1
    rwa [sub_add_cancel] at this

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in `U^m(𝔅_β)` for `m ≥ 1`. -/
theorem mem_relativeUnitFiltration_iff (L : LatticeChain 𝒪[F] F V) (β : A) {m : ℕ} (hm : 1 ≤ m)
    (g : G) : g ∈ relativeUnitFiltration L β m ↔ (g : A) - 1 ∈ centralizerLattice L β m := by
  constructor
  · rintro ⟨hc, hU⟩
    refine ⟨hU.2.2, ?_⟩
    change adjointMap 𝒪[F] β ((g : A) - 1) = 0
    have hc' : β * (g : A) = (g : A) * β := hc
    simp [adjointMap, mul_sub, sub_mul, hc']
  · rintro ⟨hP, hk⟩
    refine ⟨?_, L.mem_unitFiltration_of_sub_one hm hP⟩
    change β * (g : A) = (g : A) * β
    have hk' : adjointMap 𝒪[F] β ((g : A) - 1) = 0 := hk
    simp only [adjointMap, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_sub, sub_mul, mul_one, one_mul] at hk'
    rw [sub_eq_zero] at hk'
    have := congrArg (· + β) hk'
    simpa using this

end Chains

section Comparison

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- For two simple strata, the index of `J¹₁ ∩ J¹₂` in `J¹₁` is the index of the corresponding
lattices. -/
theorem relIndex_simpleJGroup_eq (S₁ S₂ : Stratum 𝒪[F] F V) (q₁ : S₁.DefiningSequenceChoice)
    (q₂ : S₂.DefiningSequenceChoice)
    (hcar₁ : (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set G) =
      simpleJCarrier S₁.chain S₁.n S₁.b q₁.tail 1)
    (hcar₂ : (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 : Set G) =
      simpleJCarrier S₂.chain S₂.n S₂.b q₂.tail 1) :
    (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex
        (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) =
      (simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1).toAddSubgroup.relIndex
        (simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1).toAddSubgroup := by
  let L₁ := S₁.chain
  let 𝔍₁ := simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1
  let 𝔍₂ := simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1
  have hfull := (isFullSubmodule_simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1).inf
    (isFullSubmodule_simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1)
  obtain ⟨m, hm, hmle⟩ := L₁.exists_endFiltration_le_of_isFull hfull
  have hfg : (𝔍₁ ⊓ 𝔍₂).FG := Submodule.FG.of_le (fg_simpleJLayer _ _ _ _ 1) inf_le_left
  obtain ⟨N, hN⟩ := (L₁.isFullSubmodule_endFiltration m).exists_pow_smul_le hfg
  have hfin := relIndex_ne_zero_of_pow_smul_le hfg hN
  have hQ : (𝔍₁ ⊓ 𝔍₂).toAddSubgroup = 𝔍₁.toAddSubgroup ⊓ 𝔍₂.toAddSubgroup :=
    AddSubgroup.ext fun _ => Submodule.mem_inf
  rw [hQ] at hfin
  have hDQ : (L₁.endFiltration m).toAddSubgroup ≤ 𝔍₁.toAddSubgroup ⊓ 𝔍₂.toAddSubgroup := by
    rw [← hQ]
    exact hmle
  rw [← Subgroup.inf_relIndex_left, ← AddSubgroup.inf_relIndex_left]
  refine relIndex_eq_of_sub_one_mem_of_finite_relIndex (P := 𝔍₁.toAddSubgroup)
    (Q := 𝔍₁.toAddSubgroup ⊓ 𝔍₂.toAddSubgroup) (D := (L₁.endFiltration m).toAddSubgroup)
    inf_le_left hDQ (mem_simpleJGroup_one_iff _ _ _ _ hcar₁) ?_ ?_ ?_ hfin
  · intro g
    rw [Subgroup.mem_inf, mem_simpleJGroup_one_iff _ _ _ _ hcar₁ g,
      mem_simpleJGroup_one_iff _ _ _ _ hcar₂ g, AddSubgroup.mem_inf]
    exact Iff.rfl
  · intro x hx
    have hx1 : x ∈ L₁.endFiltration 1 := (Submodule.mem_inf.mp hx).2
    obtain ⟨g, -, hg⟩ := L₁.exists_mem_unitFiltration le_rfl hx1
    exact ⟨g, hg⟩
  · intro g hg d hd
    have hg0 : (g : A) ∈ L₁.endFiltration 0 :=
      L₁.mem_order_iff_mem_endFiltration.1
        (simpleJGroup_le_unitFiltration S₁.chain S₁.n S₁.b q₁.tail 1 hg).1
    have := L₁.mul_mem_endFiltration hg0 hd
    rwa [zero_add] at this

/-- The index of `U¹(𝔅₁) ∩ U¹(𝔅₂)` in `U¹(𝔅₁)` is the index of the centralizer lattices. -/
theorem relIndex_relativeUnitFiltration_eq (L₁ L₂ : LatticeChain 𝒪[F] F V) (β : A) :
    (relativeUnitFiltration L₂ β 1).relIndex (relativeUnitFiltration L₁ β 1) =
      (centralizerLattice L₂ β 1).toAddSubgroup.relIndex
        (centralizerLattice L₁ β 1).toAddSubgroup := by
  let P₁ := centralizerLattice L₁ β 1
  let P₂ := centralizerLattice L₂ β 1
  obtain ⟨m₀, hm₀, hm₀le⟩ := L₁.exists_endFiltration_le_of_isFull (L₂.isFullSubmodule_endFiltration 1)
  let m := max m₀ 1
  have hmle : L₁.endFiltration m ≤ L₂.endFiltration 1 :=
    (L₁.endFiltration_antitone (by exact_mod_cast le_max_left m₀ 1)).trans hm₀le
  let D := centralizerLattice L₁ β m
  have hDP₁ : D ≤ P₁ := inf_le_inf_right _ (L₁.endFiltration_antitone (by
    exact_mod_cast le_max_right m₀ 1))
  have hDP₂ : D ≤ P₂ := inf_le_inf_right _ hmle
  have hQ : (P₁ ⊓ P₂).toAddSubgroup = P₁.toAddSubgroup ⊓ P₂.toAddSubgroup :=
    AddSubgroup.ext fun _ => Submodule.mem_inf
  have hDQ : D.toAddSubgroup ≤ P₁.toAddSubgroup ⊓ P₂.toAddSubgroup := by
    rw [← hQ]
    exact le_inf hDP₁ hDP₂
  -- finiteness of `[P₁ : D]`
  have hPfg : P₁.FG := Submodule.FG.of_le (L₁.fg_endFiltration 1) inf_le_left
  have hpow : 𝓂[F] ^ m • P₁ ≤ D := by
    rw [Submodule.smul_le]
    intro r hr x hx
    refine ⟨?_, ?_⟩
    · have h1 : r • x ∈ 𝓂[F] ^ m • L₁.endFiltration 1 := Submodule.smul_mem_smul hr hx.1
      rw [L₁.pow_smul_endFiltration] at h1
      exact L₁.endFiltration_antitone (by have := L₁.period_pos; nlinarith) h1
    · have hx2 : adjointMap 𝒪[F] β x = 0 := hx.2
      change adjointMap 𝒪[F] β (r • x) = 0
      rw [map_smul, hx2, smul_zero]
  have hfinP := relIndex_ne_zero_of_pow_smul_le hPfg hpow
  have hfin : D.toAddSubgroup.relIndex (P₁.toAddSubgroup ⊓ P₂.toAddSubgroup) ≠ 0 := by
    intro h0
    apply hfinP
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hDQ inf_le_left, h0, zero_mul]
  have hm1 : 1 ≤ m := le_max_right _ _
  rw [← Subgroup.inf_relIndex_left, ← AddSubgroup.inf_relIndex_left]
  refine relIndex_eq_of_sub_one_mem_of_finite_relIndex (P := P₁.toAddSubgroup)
    (Q := P₁.toAddSubgroup ⊓ P₂.toAddSubgroup) (D := D.toAddSubgroup)
    inf_le_left hDQ (mem_relativeUnitFiltration_iff L₁ β le_rfl) ?_ ?_ ?_ hfin
  · intro g
    rw [Subgroup.mem_inf, mem_relativeUnitFiltration_iff L₁ β le_rfl g,
      mem_relativeUnitFiltration_iff L₂ β le_rfl g, AddSubgroup.mem_inf]
    exact Iff.rfl
  · intro x hx
    obtain ⟨g, -, hg⟩ := L₁.exists_mem_unitFiltration le_rfl (Submodule.mem_inf.mp hx).1
    exact ⟨g, hg⟩
  · intro g hg d hd
    obtain ⟨hc, hU⟩ := hg
    have hg0 : (g : A) ∈ L₁.endFiltration 0 := L₁.mem_order_iff_mem_endFiltration.1 hU.1
    obtain ⟨hdm, hdk⟩ := Submodule.mem_inf.mp hd
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have := L₁.mul_mem_endFiltration hg0 hdm
      rwa [zero_add] at this
    · have hdk' : adjointMap 𝒪[F] β d = 0 := hdk
      have hc' : β * (g : A) = (g : A) * β := hc
      change adjointMap 𝒪[F] β ((g : A) * d) = 0
      simp only [adjointMap, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] at hdk' ⊢
      rw [← mul_assoc, hc', mul_assoc, sub_eq_zero.mp hdk', mul_assoc, sub_self]

/-- The index of `H¹` in `J¹` is the index of the level-one lattices. -/
theorem relIndex_simpleHGroup_simpleJGroup (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A)
    (hcarH : (simpleHGroup L n β tail 1 : Set G) = simpleHCarrier L n β tail 1)
    (hcarJ : (simpleJGroup L n β tail 1 : Set G) = simpleJCarrier L n β tail 1)
    (hHJ : simpleHLayer L n β tail 1 ≤ simpleJLayer L n β tail 1) :
    (simpleHGroup L n β tail 1).relIndex (simpleJGroup L n β tail 1) =
      (simpleHLayer L n β tail 1).toAddSubgroup.relIndex
        (simpleJLayer L n β tail 1).toAddSubgroup := by
  obtain ⟨m, hm, hmle⟩ := L.exists_endFiltration_le_of_isFull
    (isFullSubmodule_simpleHLayer L n β tail 1)
  obtain ⟨N, hN⟩ := (L.isFullSubmodule_endFiltration m).exists_pow_smul_le
    (fg_simpleHLayer L n β tail 1)
  refine relIndex_eq_of_sub_one_mem_of_finite_relIndex (D := (L.endFiltration m).toAddSubgroup) hHJ hmle
    (mem_simpleJGroup_one_iff _ _ _ _ hcarJ) (mem_simpleHGroup_one_iff _ _ _ _ hcarH) ?_ ?_
    (relIndex_ne_zero_of_pow_smul_le (fg_simpleHLayer L n β tail 1) hN)
  · intro x hx
    obtain ⟨g, -, hg⟩ := L.exists_mem_unitFiltration le_rfl (Submodule.mem_inf.mp hx).2
    exact ⟨g, hg⟩
  · intro g hg d hd
    have hg0 : (g : A) ∈ L.endFiltration 0 :=
      L.mem_order_iff_mem_endFiltration.1 (simpleJGroup_le_unitFiltration L n β tail 1 hg).1
    have := L.mul_mem_endFiltration hg0 hd
    rwa [zero_add] at this

/-- For two simple strata with the same element, the generalized group index of the level-one
groups `J¹` is the generalized index of their lattices. -/
theorem groupIndexRatio_simpleJGroup_eq (S₁ S₂ : Stratum 𝒪[F] F V)
    (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice)
    (hcar₁ : (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Set G) =
      simpleJCarrier S₁.chain S₁.n S₁.b q₁.tail 1)
    (hcar₂ : (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1 : Set G) =
      simpleJCarrier S₂.chain S₂.n S₂.b q₂.tail 1) :
    groupIndexRatio (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1)
        (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) =
      indexRatio (simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1).toAddSubgroup
        (simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1).toAddSubgroup := by
  rw [groupIndexRatio, indexRatio, relIndex_simpleJGroup_eq S₁ S₂ q₁ q₂ hcar₁ hcar₂,
    relIndex_simpleJGroup_eq S₂ S₁ q₂ q₁ hcar₂ hcar₁]

/-- The generalized group index of `U¹(𝔅₁)` and `U¹(𝔅₂)` is the generalized index of the
centralizer lattices `𝔔₁` and `𝔔₂`. -/
theorem groupIndexRatio_relativeUnitFiltration_eq (L₁ L₂ : LatticeChain 𝒪[F] F V) (β : A) :
    groupIndexRatio (relativeUnitFiltration L₁ β 1) (relativeUnitFiltration L₂ β 1) =
      indexRatio (centralizerLattice L₁ β 1).toAddSubgroup
        (centralizerLattice L₂ β 1).toAddSubgroup := by
  rw [groupIndexRatio, indexRatio, relIndex_relativeUnitFiltration_eq L₁ L₂ β,
    relIndex_relativeUnitFiltration_eq L₂ L₁ β]

theorem indexRatio_nonneg {X : Type*} [AddCommGroup X] (P Q : AddSubgroup X) :
    0 ≤ indexRatio P Q :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **BK93 (5.1.2).** Let `[𝔄ᵢ, nᵢ, 0, β]`, `i = 1, 2`, be simple strata with the same element,
and let `dᵢ` satisfy `dᵢ² = (J¹ᵢ : H¹ᵢ)`, as the dimension of a Heisenberg representation of
`J¹(β, 𝔄ᵢ)` does. Then `d₁ (U¹(𝔅₁) : U¹(𝔅₂)) = d₂ (J¹(β, 𝔄₁) : J¹(β, 𝔄₂))` for the generalized
group indices. -/
theorem dimension_mul_groupIndexRatio_eq
    (hGroups : SimpleStratumGroupPropertiesStatement.{uF, uV})
    (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b) (hr₁ : S₁.r = 0) (hr₂ : S₂.r = 0)
    (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple) (q₁ : S₁.DefiningSequenceChoice)
    (q₂ : S₂.DefiningSequenceChoice) {d₁ d₂ : ℕ}
    (hd₁ : d₁ ^ 2 = (simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
      (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1))
    (hd₂ : d₂ ^ 2 = (simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex
      (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1)) :
    (d₁ : ℚ) * groupIndexRatio (relativeUnitFiltration S₁.chain S₁.b 1)
        (relativeUnitFiltration S₂.chain S₂.b 1) =
      (d₂ : ℚ) * groupIndexRatio (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1)
        (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1) := by
  have hc₁ := (hGroups F V S₁ hr₁ hs₁ q₁).1 1
  have hc₂ := (hGroups F V S₂ hr₂ hs₂ q₂).1 1
  let 𝔥₁ := simpleHLayer S₁.chain S₁.n S₁.b q₁.tail 1
  let 𝔥₂ := simpleHLayer S₂.chain S₂.n S₂.b q₂.tail 1
  let 𝔍₁ := simpleJLayer S₁.chain S₁.n S₁.b q₁.tail 1
  let 𝔍₂ := simpleJLayer S₂.chain S₂.n S₂.b q₂.tail 1
  have hHJ₁ : 𝔥₁ ≤ 𝔍₁ := inf_le_inf_right _ (simpleHLattice_le_simpleJLattice _ _ _ _)
  have hHJ₂ : 𝔥₂ ≤ 𝔍₂ := inf_le_inf_right _ (simpleHLattice_le_simpleJLattice _ _ _ _)
  rw [relIndex_simpleHGroup_simpleJGroup _ _ _ _ hc₁.1 hc₁.2 hHJ₁] at hd₁
  rw [relIndex_simpleHGroup_simpleJGroup _ _ _ _ hc₂.1 hc₂.2 hHJ₂] at hd₂
  have hU : relativeUnitFiltration S₂.chain S₂.b 1 = relativeUnitFiltration S₂.chain S₁.b 1 := by
    rw [hb]
  have hQ : centralizerLattice S₂.chain S₂.b 1 = centralizerLattice S₂.chain S₁.b 1 := by
    rw [hb]
  rw [groupIndexRatio_simpleJGroup_eq S₁ S₂ q₁ q₂ hc₁.2 hc₂.2, hU,
    groupIndexRatio_relativeUnitFiltration_eq]
  have hid := simpleLayer_indexRatio_identity S₁ S₂ hb hr₁ hr₂ hs₁ hs₂ q₁ q₂
  rw [hQ] at hid
  -- the common sublattice `D = 𝔥₁ ∩ 𝔥₂`
  let D := 𝔥₁.toAddSubgroup ⊓ 𝔥₂.toAddSubgroup
  have hDH₁ : D.relIndex 𝔥₁.toAddSubgroup ≠ 0 := by
    rw [AddSubgroup.inf_relIndex_left]
    exact relIndex_ne_zero_of_isFull (isFullSubmodule_simpleHLayer _ _ _ _ 1)
      (isFullSubmodule_simpleHLayer _ _ _ _ 1) (fg_simpleHLayer _ _ _ _ 1)
  have hDH₂ : D.relIndex 𝔥₂.toAddSubgroup ≠ 0 := by
    rw [AddSubgroup.inf_relIndex_right]
    exact relIndex_ne_zero_of_isFull (isFullSubmodule_simpleHLayer _ _ _ _ 1)
      (isFullSubmodule_simpleHLayer _ _ _ _ 1) (fg_simpleHLayer _ _ _ _ 1)
  have hx₁ : 𝔥₁.toAddSubgroup.relIndex 𝔍₁.toAddSubgroup ≠ 0 :=
    relIndex_ne_zero_of_isFull (isFullSubmodule_simpleJLayer _ _ _ _ 1)
      (isFullSubmodule_simpleHLayer _ _ _ _ 1) (fg_simpleJLayer _ _ _ _ 1)
  have hx₂ : 𝔥₂.toAddSubgroup.relIndex 𝔍₂.toAddSubgroup ≠ 0 :=
    relIndex_ne_zero_of_isFull (isFullSubmodule_simpleJLayer _ _ _ _ 1)
      (isFullSubmodule_simpleHLayer _ _ _ _ 1) (fg_simpleJLayer _ _ _ _ 1)
  have hm₁ := AddSubgroup.relIndex_mul_relIndex D 𝔥₁.toAddSubgroup 𝔍₁.toAddSubgroup
    inf_le_left hHJ₁
  have hm₂ := AddSubgroup.relIndex_mul_relIndex D 𝔥₂.toAddSubgroup 𝔍₂.toAddSubgroup
    inf_le_right hHJ₂
  have hDJ₁ : D.relIndex 𝔍₁.toAddSubgroup ≠ 0 := by rw [← hm₁]; exact mul_ne_zero hDH₁ hx₁
  have hh : indexRatio 𝔥₁.toAddSubgroup 𝔥₂.toAddSubgroup =
      (D.relIndex 𝔥₁.toAddSubgroup : ℚ) / D.relIndex 𝔥₂.toAddSubgroup :=
    indexRatio_eq_of_le inf_le_left inf_le_right hDH₁
  have hj : indexRatio 𝔍₁.toAddSubgroup 𝔍₂.toAddSubgroup =
      (D.relIndex 𝔍₁.toAddSubgroup : ℚ) / D.relIndex 𝔍₂.toAddSubgroup :=
    indexRatio_eq_of_le (inf_le_left.trans hHJ₁) (inf_le_right.trans hHJ₂) hDJ₁
  rw [← hm₁, ← hm₂] at hj
  have hq₁ : ((d₁ : ℚ)) ^ 2 = 𝔥₁.toAddSubgroup.relIndex 𝔍₁.toAddSubgroup := by
    exact_mod_cast hd₁
  have hq₂ : ((d₂ : ℚ)) ^ 2 = 𝔥₂.toAddSubgroup.relIndex 𝔍₂.toAddSubgroup := by
    exact_mod_cast hd₂
  have hp₂ : (D.relIndex 𝔥₂.toAddSubgroup : ℚ) ≠ 0 := by exact_mod_cast hDH₂
  have hy₂ : (𝔥₂.toAddSubgroup.relIndex 𝔍₂.toAddSubgroup : ℚ) ≠ 0 := by exact_mod_cast hx₂
  have key : ((d₂ : ℚ) * indexRatio 𝔍₁.toAddSubgroup 𝔍₂.toAddSubgroup) ^ 2 =
      ((d₁ : ℚ) * indexRatio (centralizerLattice S₁.chain S₁.b 1).toAddSubgroup
        (centralizerLattice S₂.chain S₁.b 1).toAddSubgroup) ^ 2 := by
    rw [mul_pow, mul_pow, ← hid, hq₁, hq₂, hh, hj]
    push_cast
    field_simp
  exact ((pow_left_inj₀ (mul_nonneg (Nat.cast_nonneg _) (indexRatio_nonneg _ _))
    (mul_nonneg (Nat.cast_nonneg _) (indexRatio_nonneg _ _)) two_ne_zero).mp key).symm

end Comparison

end Langlands.BushnellKutzko
