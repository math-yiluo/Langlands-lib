import Langlands.BushnellKutzko.SimpleCharacterIntertwiningInduction
import Langlands.BushnellKutzko.SimpleCharacterSuffixGroups
import Langlands.BushnellKutzko.SimpleCharacterJNormalizer

/-! # Intertwining of a simple character inside `U^m(𝔄)` (BK93 (8.1.8)–(8.1.9))

An element of `U^m(𝔄)` that intertwines a simple character `θ ∈ C(𝔄, m, β)` lies in
`J^m(β, 𝔄)`. -/

noncomputable section

open ValuativeRel
open scoped Classical Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type uV} [AddCommGroup V] [Module F V]

local notation "O" => 𝒪[F]
local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "J[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "Y[" S "," q "," m "]" => simpleCharacterIntertwiningFactor S q m
local notation "B[" S "]" => (centralizerUnitGroup (Stratum.b S) : Set G)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The centralizer order `𝔅_β = 𝔄 ∩ B` lies in the lattice `𝔍(β, 𝔄)`. -/
theorem centralizerLattice_le_simpleJLattice (L : LatticeChain O F V) (n : ℤ) (β : A)
    (tail : List A) : centralizerLattice L β 0 ≤ simpleJLattice L n β tail := by
  cases tail <;> exact le_sup_left

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of `U^m(𝔄)` whose difference from `1` lies in `𝔍(β, 𝔄)` lies in `J^m(β, 𝔄)`. -/
theorem mem_simpleJGroup_of_sub_one_mem {L : LatticeChain O F V} {n : ℤ} {β : A}
    {tail : List A} {m : ℕ} {g : G} (hg : g ∈ L.unitFiltration m)
    (h : (g : A) - 1 ∈ simpleJLattice L n β tail) : g ∈ simpleJGroup L n β tail m := by
  apply Subgroup.subset_closure
  refine ⟨hg, ?_⟩
  have h1 : (1 : A) ∈ simpleJLattice L n β tail := by
    apply centralizerLattice_le_simpleJLattice L n β tail
    refine Submodule.mem_inf.mpr ⟨(L.mem_order_iff_mem_endFiltration).1 (one_mem L.order), ?_⟩
    rw [LinearMap.mem_ker]
    change β * 1 - 1 * β = 0
    rw [mul_one, one_mul, sub_self]
  simpa using add_mem h h1

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A unit of `U^m(𝔄)` commuting with `β` differs from `1` by an element of `𝔅_β`. -/
theorem sub_one_mem_centralizerLattice {L : LatticeChain O F V} {β : A} {m : ℕ} {g : G}
    (hg : g ∈ L.unitFiltration m) (hc : β * (g : A) = (g : A) * β) :
    (g : A) - 1 ∈ centralizerLattice L β 0 := by
  refine Submodule.mem_inf.mpr ⟨L.endFiltration_antitone (by omega) hg.2.2, ?_⟩
  rw [LinearMap.mem_ker]
  change β * ((g : A) - 1) - ((g : A) - 1) * β = 0
  rw [mul_sub, sub_mul, hc, mul_one, one_mul, sub_sub_sub_cancel_right, sub_self]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For `r / 2 ≤ m < r`, a simple character in `C(𝔄, m, β)` with a nonempty defining-sequence
tail `γ :: tail` agrees with `θ₀ ψ_{β−γ}` for some `θ₀ ∈ C(𝔄, m, γ)`; this is the defining
clause of `simpleCharacters`. -/
theorem simpleCharacters_high_twist (ψF : AddChar F ℂ) (S : Stratum O F V)
    (q : S.DefiningSequenceChoice) {c : A} {tail : List A} (ht : q.tail = c :: tail)
    {r m : ℕ} (hcrit : criticalExponent S.chain S.b = ((-(r : ℤ) : ℤ) : WithBot ℤ))
    (hm : r / 2 ≤ m) (hmr : m < r) {θ : H[S,q] (m + 1) →* ℂˣ} (hθ : θ ∈ C[ψF,S,q] m) :
    ∃ θ₀ ∈ simpleCharacters ψF S.chain S.n c tail m,
      characterAgreesOn (H[S,q] (m + 1)) θ θ₀ (elementCharacter (traceCharacter ψF) (S.b - c)) := by
  have hf := finiteCriticalDepth_of_criticalExponent_eq S.chain S.n (r : ℤ) S.b hcrit
  have h₁ : (m : ℤ) < finiteCriticalDepth S.chain S.n S.b := by rw [hf]; omega
  have h₂ : (finiteCriticalDepth S.chain S.n S.b / 2).toNat = r / 2 := by rw [hf]; omega
  generalize hu : q.tail = t at θ hθ ⊢
  have he : t = c :: tail := hu.symm.trans ht
  clear hu
  subst t
  simp only [simpleCharacters, ite_eq_left h₁] at hθ
  rw [h₂, max_eq_left hm] at hθ
  exact hθ.2.2

/-- **BK93 (8.1.8)–(8.1.9).** Let `[𝔄, n, 0, β]` be simple with a defining sequence, `m < n`
below the critical depth, and `θ ∈ C(𝔄, m, β)`. An element of `U^m(𝔄)` intertwining `θ` lies
in `J^m(β, 𝔄)`. -/
theorem mem_simpleJGroup_of_mem_unitFiltration_of_mem_intertwining
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum O F V) (hS0 : S.r = 0) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (m : ℕ) (hmn : (m : ℤ) < S.n) (hmc : ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b)
    {θ : H[S,q] (m + 1) →* ℂˣ} (hθ : θ ∈ C[ψF,S,q] m)
    {g : G} (hg : g ∈ S.chain.unitFiltration m) (hgI : g ∈ characterSelfIntertwining θ) :
    g ∈ J[S,q] m := by
  have bounded (d : ℕ) : ∀ (S : Stratum O F V), S.r = 0 → S.IsSimple →
      ∀ (q : S.DefiningSequenceChoice), q.steps < d → ∀ m : ℕ, (m : ℤ) < S.n →
      ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b →
      ∀ θ ∈ C[ψF,S,q] m, ∀ g ∈ S.chain.unitFiltration m,
        g ∈ characterSelfIntertwining θ → g ∈ J[S,q] m := by
    induction d with
    | zero =>
      intro S _ _ q hq
      omega
    | succ d ih =>
      intro S hS0 hS q hq m hmn hmc θ hθ g hg hgI
      by_cases hb : elementAlgebra S.b = ⊥
      · apply mem_simpleJGroup_of_sub_one_mem hg
        apply centralizerLattice_le_simpleJLattice
        refine Submodule.mem_inf.mpr ⟨S.chain.endFiltration_antitone (by omega) hg.2.2, ?_⟩
        rw [LinearMap.mem_ker]
        change S.b * ((g : A) - 1) - ((g : A) - 1) * S.b = 0
        have hc : S.b ∈ (⊥ : Subalgebra F A) := hb ▸ Algebra.self_mem_adjoin_singleton F S.b
        obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hc
        rw [← ha, Algebra.commutes, sub_self]
      · obtain ⟨r, hr, hrn, hcrit⟩ := criticalDepth_of_simple S hS0 hS q hb
        have hdepth := SimpleStratumLattice.simpleCriticalDepth_eq S.chain hcrit
        have hmr : m < r := by
          rw [hdepth, WithTop.coe_lt_coe] at hmc
          exact_mod_cast hmc
        rcases le_or_gt m (r / 2) with hm | hm
        · -- Below the cutoff the intertwining is `J^{⌊(r+1)/2⌋} B^× J^{⌊(r+1)/2⌋}`.
          have hI := simpleCharacterSelfIntertwining ψF hψ S hS0 hS q m hmn hmc hθ
          rw [simpleCharacterIntertwiningFactor_eq_cutoffJ_of_le S hS0 hS q hcrit hmr hm] at hI
          rw [hI] at hgI
          obtain ⟨xb, hxb, y, hy, rfl⟩ := Set.mem_mul.mp hgI
          obtain ⟨x, hx, b, hbB, rfl⟩ := Set.mem_mul.mp hxb
          have hJm : J[S,q] ((r + 1) / 2) ≤ J[S,q] m :=
            simpleJGroup_antitone _ _ _ _ (by omega)
          have hxU : x ∈ S.chain.unitFiltration m :=
            simpleJGroup_le_unitFiltration _ _ _ _ _ (hJm hx)
          have hyU : y ∈ S.chain.unitFiltration m :=
            simpleJGroup_le_unitFiltration _ _ _ _ _ (hJm hy)
          have hbU : b ∈ S.chain.unitFiltration m := by
            have he : b = x⁻¹ * (x * b * y) * y⁻¹ := by group
            rw [he]
            exact mul_mem (mul_mem (inv_mem hxU) hg) (inv_mem hyU)
          have hbJ : b ∈ J[S,q] m := mem_simpleJGroup_of_sub_one_mem hbU
            (centralizerLattice_le_simpleJLattice _ _ _ _
              (sub_one_mem_centralizerLattice hbU hbB))
          exact mul_mem (mul_mem (hJm hx) hbJ) (hJm hy)
        · by_cases hq0 : q.steps = 0
          · -- Terminal: `𝔍^m = 𝔓^m` above the cutoff `⌊(n+1)/2⌋`, and `n = r`.
            have hn : S.n = (r : ℤ) := level_eq_of_terminal_of_criticalExponent_eq q hq0 hcrit
            have htail : q.tail = [] := List.length_eq_zero_iff.mp (by
              simpa only [Stratum.DefiningSequenceChoice.tail, List.length_ofFn] using hq0)
            apply mem_simpleJGroup_of_sub_one_mem hg
            rw [htail]
            apply le_sup_right (a := centralizerLattice S.chain S.b 0)
            refine S.chain.endFiltration_antitone ?_ hg.2.2
            unfold simpleJCutoff
            rw [hn]
            omega
          · -- Nonterminal: pass to the next element `γ` of the defining sequence.
            obtain ⟨T, q', s, hL, hn, hT0, hT, -, hs, hTc, hδ, htail, hlt, hH, hJ⟩ :=
              exists_simpleCharacterSuffix S hS0 hS q (Nat.pos_of_ne_zero hq0)
            have hrs : r = s := by
              exact_mod_cast neg_injective (WithBot.coe_injective (hcrit.symm.trans hs))
            subst s
            rcases T with ⟨L', n', t', c, hlt', hval'⟩
            change L' = S.chain at hL
            change n' = S.n at hn
            change t' = 0 at hT0
            subst L' n' t'
            let T : Stratum O F V := ⟨S.chain, S.n, 0, c, hlt', hval'⟩
            have hcr : ((r : ℤ) : WithTop ℤ) < simpleCriticalDepth T.chain T.b :=
              simpleCriticalDepth_gt_of_criticalExponent_lt (L := S.chain) (β := c) hTc
            have hcm : ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth T.chain T.b :=
              (WithTop.coe_lt_coe.mpr (by exact_mod_cast hmr : (m : ℤ) < r)).trans hcr
            obtain ⟨θ₀, hθ₀, hagree⟩ :=
              simpleCharacters_high_twist ψF S q htail hcrit hm.le hmr hθ
            have hHm := hH m hm.le
            have hgI₀ : g ∈ characterSelfIntertwining θ₀ := by
              intro h hh
              have h1 : (h : G) ∈ H[S,q] (m + 1) := by rw [hHm]; exact h.2
              have h2 : g * (h : G) * g⁻¹ ∈ H[S,q] (m + 1) := by rw [hHm]; exact hh
              have e := hgI ⟨h, h1⟩ h2
              obtain ⟨a1, b1, v1⟩ := hagree ⟨_, h2⟩
              obtain ⟨a2, b2, v2⟩ := hagree ⟨_, h1⟩
              have hhU : (h : G) ∈ S.chain.unitFiltration (m + 1) :=
                simpleHGroup_le_unitFiltration _ _ _ _ _ h.2
              have hψc := elementCharacter_conj_eq_of_depth S.chain ψF hψ hδ
                (k := m) (l := m + 1) (by omega) (by push_cast; omega) hg hhU
              have hne : elementCharacter (traceCharacter ψF) (S.b - c) (h : G) ≠ 0 := by
                intro h0
                have hmul := (traceCharacter ψF).map_add_eq_mul
                  ((S.b - c) * (((h : G) : A) - 1)) (-((S.b - c) * (((h : G) : A) - 1)))
                rw [add_neg_cancel, AddChar.map_zero_eq_one] at hmul
                rw [elementCharacter_apply] at h0
                rw [h0, zero_mul] at hmul
                exact one_ne_zero hmul
              apply Units.ext
              change ((θ ⟨_, h2⟩ : ℂˣ) : ℂ) = _ at v1
              change ((θ ⟨_, h1⟩ : ℂˣ) : ℂ) = _ at v2
              rw [e, hψc] at v1
              rw [v2] at v1
              exact (mul_right_cancel₀ hne v1).symm
            have hgJ := ih T rfl hT q' (by omega) m hmn hcm θ₀ hθ₀ g hg hgI₀
            rw [hJ m (by omega)]
            exact hgJ
  exact bounded (q.steps + 1) S hS0 hS q (by omega) m hmn hmc θ hθ g hg hgI

end Langlands.BushnellKutzko
