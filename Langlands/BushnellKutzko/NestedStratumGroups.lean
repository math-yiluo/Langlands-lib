import Langlands.BushnellKutzko.LatticeRefinementBounds
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.HeisenbergCharacterLocalData
import Langlands.BushnellKutzko.BetaExtension
import Langlands.BushnellKutzko.HeisenbergRepresentation
import Langlands.BushnellKutzko.SimpleCharacterCommutatorStep
import Langlands.BushnellKutzko.NormalizerProof

/-!
# Subgroups of a simple stratum and of a refinement of its lattice chain
-/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uO uF uV

section Index

variable {G : Type*} [Group G]

/-- If every element of `Γ` is a product `k * j` with `k ∈ K ≤ Γ` and `j ∈ J`, then the index
of `J ∩ Γ` in `Γ` is finite as soon as the index of `J ∩ K` in `K` is. -/
theorem relIndex_ne_zero_of_forall_mul {J K Γ : Subgroup G} (hKΓ : K ≤ Γ)
    (hΓ : ∀ γ ∈ Γ, ∃ k ∈ K, ∃ j ∈ J, γ = k * j) (h : J.relIndex K ≠ 0) :
    J.relIndex Γ ≠ 0 := by
  rw [Subgroup.relIndex, Subgroup.index_ne_zero_iff_finite] at h ⊢
  let f : K ⧸ J.subgroupOf K → Γ ⧸ J.subgroupOf Γ :=
    Quotient.map' (Subgroup.inclusion hKΓ) fun a b hab => by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hab ⊢
      simpa using hab
  refine Finite.of_surjective f fun c => ?_
  induction c using QuotientGroup.induction_on with
  | H γ =>
    obtain ⟨k, hk, j, hj, hkj⟩ := hΓ γ γ.2
    refine ⟨((⟨k, hk⟩ : K) : K ⧸ J.subgroupOf K), ?_⟩
    change ((Subgroup.inclusion hKΓ ⟨k, hk⟩ : Γ) : Γ ⧸ J.subgroupOf Γ) = γ
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [hkj] using hj

/-- A subgroup containing a subgroup of finite index in `K` has finite index in `K`. -/
theorem relIndex_ne_zero_of_le_left {H H' K : Subgroup G} (hH : H ≤ H') (h : H.relIndex K ≠ 0) :
    H'.relIndex K ≠ 0 :=
  ne_zero_of_dvd_ne_zero h (Subgroup.relIndex_dvd_of_le_left _ hH)

end Index

namespace LatticeChain

variable {O : Type uO} [CommRing O] {F : Type uF} [Field F] [Algebra O F]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
  {L M : LatticeChain O F V}

/-- If `M_{c(i)} = L_i` for all `i`, then `M_{c(i) + e(M) k} = L_{i + e(L) k}`. -/
theorem lattice_add_period_mul_of_refinement {c : ℤ → ℤ}
    (hc : ∀ i, M.lattice (c i) = L.lattice i) (k : ℕ) (i : ℤ) :
    M.lattice (c i + ((M.period * k : ℕ) : ℤ)) = L.lattice (i + ((L.period * k : ℕ) : ℤ)) := by
  induction k with
  | zero => simpa using hc i
  | succ k ih =>
    have h1 : c i + ((M.period * (k + 1) : ℕ) : ℤ) =
        (c i + ((M.period * k : ℕ) : ℤ)) + (M.period : ℤ) := by
      push_cast
      ring
    have h2 : i + ((L.period * (k + 1) : ℕ) : ℤ) =
        (i + ((L.period * k : ℕ) : ℤ)) + (L.period : ℤ) := by
      push_cast
      ring
    rw [h1, h2, M.lattice_add_period, L.lattice_add_period, ih]

/-- If every lattice of `L` is a lattice of `M`, then `𝔓_M^{e(M) k} ⊆ 𝔓_L^{e(L) k}`. -/
theorem endFiltration_period_mul_le_of_refinement (h : ∀ i, ∃ j, M.lattice j = L.lattice i)
    (k : ℕ) :
    M.endFiltration ((M.period * k : ℕ) : ℤ) ≤ L.endFiltration ((L.period * k : ℕ) : ℤ) := by
  choose c hc using h
  intro x hx i v hv
  rw [← hc i] at hv
  rw [← lattice_add_period_mul_of_refinement hc k i]
  exact hx (c i) v hv

/-- If every lattice of `L` is a lattice of `M`, then `U^{e(M) k}(𝔄_M) ⊆ U^{e(L) k}(𝔄_L)`
for `k ≥ 1`. -/
theorem unitFiltration_period_mul_le_of_refinement (h : ∀ i, ∃ j, M.lattice j = L.lattice i)
    {k : ℕ} (hk : 1 ≤ k) :
    M.unitFiltration (M.period * k) ≤ L.unitFiltration (L.period * k) := by
  intro g hg
  have hn : 1 ≤ L.period * k :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero L.period_pos.ne' (by omega))
  obtain ⟨u, hu, heq⟩ := L.exists_mem_unitFiltration hn
    (endFiltration_period_mul_le_of_refinement h k hg.2.2)
  have hug : u = g := Units.ext (by rw [heq]; abel)
  exact hug ▸ hu

end LatticeChain

section Relative

variable {O : Type uO} [CommRing O] {F : Type uF} [Field F] [Algebra O F]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
  {L M : LatticeChain O F V}

/-- If every lattice of `L` is a lattice of `M`, then `U(𝔅_M) ⊆ U(𝔅_L)`. -/
theorem relativeUnitFiltration_zero_le_of_refinement (h : ∀ i, ∃ j, M.lattice j = L.lattice i)
    (β : Module.End F V) : relativeUnitFiltration M β 0 ≤ relativeUnitFiltration L β 0 :=
  inf_le_inf_left _ (LatticeChain.refinement_unitFiltration_bounds h).1

end Relative

section Strata

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ

/-- `U^k(𝔄)` has finite index in `U^1(𝔄)` for `k ≥ 1`. -/
theorem LatticeChain.relIndex_unitFiltration_one_ne_zero (L : LatticeChain 𝒪[F] F V) {k : ℕ}
    (hk : 1 ≤ k) : (L.unitFiltration k).relIndex (L.unitFiltration 1) ≠ 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (L.unitFiltration_finiteIndex_in_one k').index_ne_zero

/-- A subgroup containing some `U^k(𝔄)`, `k ≥ 1`, has finite index in `U^1(𝔄)`. -/
theorem relIndex_unitFiltration_one_ne_zero_of_le {L : LatticeChain 𝒪[F] F V} {H : Subgroup G}
    {k : ℕ} (hk : 1 ≤ k) (hH : L.unitFiltration k ≤ H) : H.relIndex (L.unitFiltration 1) ≠ 0 :=
  relIndex_ne_zero_of_le_left hH (L.relIndex_unitFiltration_one_ne_zero hk)

/-- The units of a depth-zero refined chain: `U(𝔅_M) U^1(𝔄_M) = U^1(𝔄_M) U(𝔅_M)` as sets. -/
theorem coe_relativeUnitFiltration_sup_unitFiltration_one (M : LatticeChain 𝒪[F] F V)
    (β : Module.End F V) :
    ((relativeUnitFiltration M β 0 ⊔ M.unitFiltration 1 : Subgroup G) : Set G) =
      (M.unitFiltration 1 : Set G) * (relativeUnitFiltration M β 0 : Set G) := by
  rw [sup_comm]
  apply Subgroup.coe_mul_of_right_le_normalizer_left
  intro g hg
  rw [(normalizer F V M).2.2.1 1]
  exact ((normalizer F V M).1 0).1 hg.2

/-- A simple character `θ ∈ C(𝔄, 0, β)` forces `U^k(𝔄) ⊆ H^1(β, 𝔄)` for some `k ≥ 1`. -/
theorem exists_unitFiltration_le_simpleHGroup_one {ψF : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψF)
    (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : Module.End F V) (tail : List (Module.End F V))
    {θ : simpleHGroup L n β tail 1 →* ℂˣ} (hθ : θ ∈ simpleCharacters ψF L n β tail 0) :
    ∃ k : ℕ, 1 ≤ k ∧ L.unitFiltration k ≤ simpleHGroup L n β tail 1 := by
  obtain ⟨k, hk, hdeep⟩ := simpleCharacter_trivial_on_deep_units L n hψ β tail 0 hθ
  exact ⟨k, hk, fun g hg => (hdeep g hg).1⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `1 ≤ r` for the critical depth `r` of a simple stratum of depth zero. -/
theorem finiteCriticalDepth_ge_one (S : Stratum 𝒪[F] F V) (h0 : S.r = 0) (hS : S.IsSimple) :
    1 ≤ finiteCriticalDepth S.chain S.n S.b := by
  have hn : 0 < S.n := h0 ▸ S.r_lt_n
  have h := hS.2
  rw [h0, neg_zero] at h
  unfold finiteCriticalDepth simpleCriticalDepth
  cases hr : criticalExponent S.chain S.b with
  | bot =>
    change 1 ≤ (⊤ : WithTop ℤ).untopD S.n
    simp only [WithTop.untopD_top]
    omega
  | coe a =>
    have ha : a < (0 : ℤ) := WithBot.coe_lt_coe.mp (hr ▸ h)
    change 1 ≤ (((-a : ℤ) : WithTop ℤ)).untopD S.n
    simp only [WithTop.untopD_coe]
    omega

/-- **Containment `J(β, 𝔄) ⊆ U(𝔅) U^1(𝔄)`** for a simple stratum of depth zero. -/
theorem simpleJ_le_relativeUnitFiltration_sup (S : Stratum 𝒪[F] F V) (h0 : S.r = 0)
    (hS : S.IsSimple) (q : S.DefiningSequenceChoice) :
    simpleJ S.chain S.n S.b q.tail ≤
      relativeUnitFiltration S.chain S.b 0 ⊔ S.chain.unitFiltration 1 := by
  intro g hg
  by_cases hE : elementAlgebra S.b = ⊥
  · apply Subgroup.mem_sup_left
    refine ⟨?_, simpleJGroup_le_unitFiltration _ _ _ _ 0 hg⟩
    have hb : S.b ∈ (⊥ : Subalgebra F (Module.End F V)) := hE ▸ Algebra.subset_adjoin rfl
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hb
    change S.b * (g : Module.End F V) = (g : Module.End F V) * S.b
    rw [← hc]
    exact Algebra.commutes c _
  · have hJcar := ((simpleStratumGroupProperties F V S h0 hS q).2.1 hE).2
    have hr := finiteCriticalDepth_ge_one S h0 hS
    have hcut : 1 ≤ simpleJCutoff (finiteCriticalDepth S.chain S.n S.b) := by
      unfold simpleJCutoff
      omega
    have hmem : g ∈ ((simpleJGroup S.chain S.n S.b q.tail 0 : Subgroup G) : Set G) := hg
    rw [hJcar 0 (by simpa using hcut.trans' zero_le_one)] at hmem
    obtain ⟨u, hu, j, hj, rfl⟩ := hmem
    refine Subgroup.mul_mem_sup hu ?_
    exact S.chain.unitFiltration_antitone (by omega)
      (simpleJGroup_le_unitFiltration _ _ _ _ _ hj)

variable {L M : LatticeChain 𝒪[F] F V}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **Containment `U(𝔅_M) J^1(β, 𝔄_L) ⊆ J(β, 𝔄_L)`** when every lattice of `L` is a lattice
of `M`. -/
theorem relativeUnitFiltration_sup_simpleJGroup_le_simpleJ
    (h : ∀ i, ∃ j, M.lattice j = L.lattice i) (n : ℤ) (β : Module.End F V)
    (tail : List (Module.End F V)) :
    relativeUnitFiltration M β 0 ⊔ simpleJGroup L n β tail 1 ≤ simpleJ L n β tail :=
  sup_le ((relativeUnitFiltration_zero_le_of_refinement h β).trans
    (relativeUnitFiltration_le_simpleJ L n β tail)) (simpleJGroup_one_le_simpleJ L n β tail)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **Containment `U(𝔅_M) J^1(β, 𝔄_L) ⊆ U(𝔅_M) U^1(𝔄_M)`** when every lattice of `L` is a
lattice of `M`. -/
theorem relativeUnitFiltration_sup_simpleJGroup_le_sup_unitFiltration
    (h : ∀ i, ∃ j, M.lattice j = L.lattice i) (n : ℤ) (β : Module.End F V)
    (tail : List (Module.End F V)) :
    relativeUnitFiltration M β 0 ⊔ simpleJGroup L n β tail 1 ≤
      relativeUnitFiltration M β 0 ⊔ M.unitFiltration 1 :=
  sup_le_sup_left ((simpleJGroup_le_unitFiltration L n β tail 1).trans
    (LatticeChain.refinement_unitFiltration_bounds h).2) _

/-- **Factorization in `U(𝔅_M) J^1(β, 𝔄_L) ∩ U^1(𝔄_M)`.** For a simple stratum `S` of depth
zero on `L` and a refinement `M` of `L`, every element of `U(𝔅_M) J^1(β, 𝔄_L)` lying in
`U^1(𝔄_M)` is a product `b j` with `b ∈ U^1(𝔅_M)` and `j ∈ J^1(β, 𝔄_L)`. -/
theorem exists_mul_of_mem_sup_simpleJGroup (S : Stratum 𝒪[F] F V) (h0 : S.r = 0)
    (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (h : ∀ i, ∃ j, M.lattice j = S.chain.lattice i) {x : G}
    (hx : x ∈ relativeUnitFiltration M S.b 0 ⊔ simpleJGroup S.chain S.n S.b q.tail 1)
    (hx1 : x ∈ M.unitFiltration 1) :
    ∃ b ∈ relativeUnitFiltration M S.b 1, ∃ j ∈ simpleJGroup S.chain S.n S.b q.tail 1,
      x = b * j := by
  have hnorm : relativeUnitFiltration M S.b 0 ≤
      Subgroup.normalizer (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) :=
    (relativeUnitFiltration_zero_le_of_refinement h S.b).trans
      ((relativeUnitFiltration_le_relativeOrderNormalizer S.chain S.b 0).trans
        ((simpleStratumGroupProperties F V S h0 hS q).2.2.1 1).2)
  have hx' : x ∈ ((relativeUnitFiltration M S.b 0 ⊔ simpleJGroup S.chain S.n S.b q.tail 1 :
      Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm] at hx'
  obtain ⟨b, hb, j, hj, rfl⟩ := hx'
  have hj1 : j ∈ M.unitFiltration 1 :=
    (LatticeChain.refinement_unitFiltration_bounds h).2
      (simpleJGroup_le_unitFiltration _ _ _ _ 1 hj)
  have hb1 : b ∈ M.unitFiltration 1 := by
    simpa using Subgroup.mul_mem _ hx1 (Subgroup.inv_mem _ hj1)
  exact ⟨b, ⟨hb.1, hb1⟩, j, hj, rfl⟩

/-- Deep units of a refinement lie in `J^1(β, 𝔄_L)` when `C(𝔄_L, 0, β)` is nonempty. -/
theorem exists_unitFiltration_le_simpleJGroup_of_refinement {ψF : AddChar F ℂ}
    (hψ : IsBKAdditiveCharacter ψF) (h : ∀ i, ∃ j, M.lattice j = L.lattice i) (n : ℤ)
    (β : Module.End F V) (tail : List (Module.End F V))
    {θ : simpleHGroup L n β tail 1 →* ℂˣ} (hθ : θ ∈ simpleCharacters ψF L n β tail 0) :
    ∃ k : ℕ, 1 ≤ k ∧ M.unitFiltration k ≤ simpleJGroup L n β tail 1 := by
  obtain ⟨k, hk, hle⟩ := exists_unitFiltration_le_simpleHGroup_one hψ L n β tail hθ
  refine ⟨M.period * k, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.period_pos.ne' (by omega)),
    ?_⟩
  refine (LatticeChain.unitFiltration_period_mul_le_of_refinement h hk).trans ?_
  refine (L.unitFiltration_antitone ?_).trans
    (hle.trans (simpleHGroup_le_simpleJGroup L n β tail 1))
  exact Nat.le_mul_of_pos_left k L.period_pos

end Strata

end Langlands.BushnellKutzko
