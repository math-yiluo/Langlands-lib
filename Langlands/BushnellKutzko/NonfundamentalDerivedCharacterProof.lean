import Langlands.BushnellKutzko.PositiveDepthDerivedCharacterProof
import Langlands.BushnellKutzko.PositiveDepthCharacterStepReduction
import Langlands.BushnellKutzko.PositiveDepthCharacterPropagationProof
import Langlands.BushnellKutzko.UnequalSplitTypeAdjust
import Langlands.BushnellKutzko.PureStratumApproximationMoyTransport
import Langlands.BushnellKutzko.PureStratumApproximationCommonBasis
import Langlands.BushnellKutzko.PureStratumApproximationChainLift
import Langlands.BushnellKutzko.SimpleCharacterTransferReduction
import Langlands.BushnellKutzko.SimpleCharacterTransferSequences
import Langlands.BushnellKutzko.SimpleCharacterTransferDepth
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.SimpleCharacterLoweringReduction
import Langlands.BushnellKutzko.SimpleStratumLabelStep

/-! # A nonfundamental derived stratum gives a simple character of smaller depth

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993), (8.1.10)–(8.1.13),
printed pp. 271–273. For a simple stratum `[𝔄, n, m, β]` with `m ≥ 1`, `θ ∈ C(𝔄, m − 1, β)`,
`c ∈ 𝔓^{-m}` and a tame corestriction `s` with `[𝔅, m, m − 1, s(c)]` not fundamental, an
irreducible representation containing `θ ψ_c` contains a simple character of a simple stratum
`[𝔄', n', m', β]` with `m'/e(𝔄') < m/e(𝔄)`. The theorem
`nonfundamentalDerivedCharacter_of_propagation` derives `NonfundamentalDerivedCharacterStatement`
from `PositiveDepthCharacterPropagationStatement` (BK93 (8.1.7)), and
`nonfundamentalDerivedCharacterByPropagation` applies it to the proof `positiveDepthCharacterPropagation` of
(8.1.7). -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

universe uF uE uV uπ

section Lattices

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The identity lies only in the nonpositive steps of the filtration. -/
private theorem le_zero_of_one_mem_endFiltration (𝓛 : LatticeChain 𝒪[F] F V) {k : ℤ}
    (h : (1 : Module.End F V) ∈ 𝓛.endFiltration k) : k ≤ 0 := by
  by_contra hk
  push Not at hk
  have hlt := 𝓛.strictAnti (show (0 : ℤ) < 0 + k by omega)
  apply (lt_iff_le_not_ge.mp hlt).2
  intro v hv
  simpa using h 0 v hv

variable {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E] [Module E V]
  [IsScalarTower F E V]

/-- **BK93 (8.1.10) and (8.1.13), lattice part.** Let `𝓛` be normalized by `E`, `s` a tame
corestriction, `m ≥ 1` and `c ∈ 𝔓^{-m}(𝓛)` with `[𝔅, m, m − 1, s(c)]` not fundamental. Then
there are a chain `𝓜` normalized by `E` and `m' ≥ 0` with `m'/e(𝓜) < m/e(𝓛)`,
`𝔓^{m'+1}(𝓜) ⊆ 𝔓^m(𝓛)`, and an element `p ∈ 𝔓^{-m}(𝓛) ∩ 𝔓^{-m'}(𝓜)` with `s(p) = s(c)`. -/
theorem exists_chain_of_not_isFundamental (𝓛 : LatticeChain 𝒪[F] F V)
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer) (s : TameCorestriction 𝒪[F] F E V)
    (m : ℕ) (hm : 0 < m) (c : 𝓛.endFiltration (-(m : ℤ)))
    (hnf : ¬ (𝓛.corestrictedStratum hE s (m : ℤ) c).IsFundamental) :
    ∃ (𝓜 : LatticeChain 𝒪[F] F V) (m' : ℕ) (p : Module.End F V),
      (∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓜.stabilizer) ∧
      p ∈ 𝓛.endFiltration (-(m : ℤ)) ∧ p ∈ 𝓜.endFiltration (-(m' : ℤ)) ∧ s p = s c ∧
      𝓜.endFiltration ((m' : ℤ) + 1) ≤ 𝓛.endFiltration (m : ℤ) ∧
      (m' : ℤ) * 𝓛.period < (m : ℤ) * 𝓜.period := by
  classical
  have := 𝓛.finiteDimensional
  -- a nilpotent element in the coset `s(c) + 𝔔^{1-m}`
  obtain ⟨y, hy, hynil⟩ : ∃ y ∈ (𝓛.corestrictedStratum hE s (m : ℤ) c).coset, IsNilpotent y := by
    by_contra hno
    push Not at hno
    exact hnf ⟨by simp [LatticeChain.corestrictedStratum], fun x hx => hno x hx⟩
  set z : Module.End E V := s c with hzdef
  have hz : z.restrictScalars F ∈ 𝓛.endFiltration (-(m : ℤ)) := by
    have h := (tameCorestriction F V E).2.2 s 𝓛 hE (-(m : ℤ))
    have hmem : s c ∈ s '' (𝓛.endFiltration (-(m : ℤ)) : Set (Module.End F V)) :=
      ⟨c, c.2, rfl⟩
    rw [h] at hmem
    exact hmem
  have hyz : (y - z).restrictScalars F ∈ 𝓛.endFiltration (-(m : ℤ) + 1) := by
    have h : (y - z) ∈ (𝓛.subfieldChain E hE).endFiltration (-((m : ℤ) - 1)) := hy
    rw [PureApproximation.mem_subfieldChain_endFiltration_iff] at h
    simpa only [neg_sub, show (1 : ℤ) - m = -m + 1 by ring] using h
  obtain ⟨𝓜, j', hM, hcov, hlt, -⟩ :=
    PureApproximation.exists_compatible_chain_of_isNilpotent 𝓛 hE hz hynil hyz
  -- `s(c) ∈ 𝔓^{j'}(𝓜)`
  have hz' : z.restrictScalars F ∈ 𝓜.endFiltration j' :=
    hcov z (by simp)
  -- the `E`-linear part of `𝔓^{1-m}(𝓛)` lies in `𝔓^{j'}(𝓜)`
  have hshift : ∀ y : Module.End E V, y.restrictScalars F ∈ 𝓛.endFiltration (-(m : ℤ) + 1) →
      y.restrictScalars F ∈ 𝓜.endFiltration j' := by
    intro y hy
    have h := hcov (z + y) (by simpa using hy)
    have h2 := sub_mem h hz'
    simpa using h2
  -- `j' ≤ 0`
  have hj' : j' ≤ 0 := by
    apply le_zero_of_one_mem_endFiltration 𝓜
    have h1 : (1 : Module.End E V).restrictScalars F ∈ 𝓛.endFiltration (-(m : ℤ) + 1) := by
      apply 𝓛.endFiltration_antitone (show -(m : ℤ) + 1 ≤ 0 by omega)
      exact (𝓛.mem_order_iff_mem_endFiltration).1 (one_mem 𝓛.order)
    exact hshift 1 h1
  set m' : ℕ := (-j').toNat with hm'def
  have hm' : (m' : ℤ) = -j' := by rw [hm'def]; omega
  -- BK93 (1.2.10)
  have hle : 𝓛.endFiltration (-(m : ℤ) + 1) ≤ 𝓜.endFiltration j' :=
    PureApproximation.endFiltration_le_of_restrict_le 𝓛 𝓜 hE hM hshift
  -- dualizing
  have hdual : 𝓜.endFiltration ((m' : ℤ) + 1) ≤ 𝓛.endFiltration (m : ℤ) := by
    intro x hx
    have hx' : x ∈ 𝓜.endFiltration (1 - j') := by
      rw [show (1 : ℤ) - j' = (m' : ℤ) + 1 by omega]
      exact hx
    have h := (𝓛.mem_endFiltration_iff_trace_mul (1 - (m : ℤ)) x).2 (by
      intro y hy
      have hy' : y ∈ 𝓜.endFiltration j' := hle (by simpa [add_comm, sub_eq_add_neg] using hy)
      exact (𝓜.mem_endFiltration_iff_trace_mul j' x).1 hx' y hy')
    simpa using h
  -- BK93 (1.3.12)
  obtain ⟨p, hp, hp', hsp⟩ :=
    PureApproximation.exists_corestriction_eq_of_mem 𝓛 𝓜 hE hM s c.2 hz'
  refine ⟨𝓜, m', p, hM, hp, ?_, hsp, hdual, ?_⟩
  · rw [hm', neg_neg]
    exact hp'
  · rw [hm']
    linarith

end Lattices

section Strata

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- **BK93 (1.4.13), on a normalized chain.** Let `[𝔄, n, r, β]` be simple and let
`𝓜` be a lattice chain normalized by `F[β]^×` with `m'/e(𝓜) < r/e(𝔄)`. Then `β` gives a simple
stratum `[𝓜, n', m', β]` on `𝓜`, where `-n'` is the `𝓜`-valuation of `β`. -/
theorem exists_simpleStratum_of_normalized (S : Stratum 𝒪[F] F V) (hS : S.IsSimple)
    (𝓜 : LatticeChain 𝒪[F] F V)
    (hM : letI := hS.1.1.fst.toField
      ∀ a : (elementAlgebra S.b)ˣ, subfieldUnits F (elementAlgebra S.b) V a ∈ 𝓜.stabilizer)
    (m' : ℕ) (hdepth : (m' : ℤ) * S.chain.period < S.r * 𝓜.period) :
    ∃ (n' : ℤ) (hmn : (m' : ℤ) < n') (hv : (-n' : WithTop ℤ) ≤ 𝓜.valuation S.b),
      (⟨𝓜, n', m', S.b, hmn, hv⟩ : Stratum 𝒪[F] F V).IsSimple := by
  let := hS.1.1.fst.toField
  have : FiniteDimensional F (elementAlgebra S.b) :=
    S.chain.finiteDimensional_subfield (elementAlgebra S.b)
  let βE : elementAlgebra S.b := ⟨S.b, Algebra.self_mem_adjoin_singleton F S.b⟩
  have hβES : subfieldEmbedding F (elementAlgebra S.b) V βE = S.b := by
    ext v; rfl
  have hgen := SimpleStratumLabel.adjoin_generator_eq_top S.b
  have hβ : βE ≠ 0 := by
    intro h0
    have h1 : S.b = 0 := congrArg Subtype.val h0
    have h2 := hS.1.2
    rw [h1, LatticeChain.valuation_zero] at h2
    exact WithTop.top_ne_coe h2
  obtain ⟨n', hv', hn'⟩ := PureApproximation.exists_valuation_of_normalized S.chain hS.1.1.snd 𝓜
    hM hβ (n := S.n) (by rw [hβES]; exact hS.1.2)
  have hk := PureApproximation.criticalExponent_lt_of_normalized S.chain 𝓜 hS.1.1.snd hM hgen
    (r := S.r) (ρ := m') (by rw [hβES]; exact hS.2) hdepth.le
  rw [hβES] at hv' hk
  have hmn : (m' : ℤ) < n' := by
    have h1 : (0 : ℤ) < S.chain.period := by exact_mod_cast S.chain.period_pos
    have h2 : (0 : ℤ) < 𝓜.period := by exact_mod_cast 𝓜.period_pos
    have h3 := S.r_lt_n
    by_contra h
    push Not at h
    nlinarith
  refine ⟨n', hmn, hv'.symm ▸ le_rfl, ⟨⟨hS.1.1.fst, hM⟩, hv'⟩, hk⟩

end Strata

section Characters

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- **BK93 Corollary (3.3.21), iterated.** For `i ≤ k < n` every simple character in `C(𝔄, k, β)` is
the restriction of one in `C(𝔄, i, β)`. -/
theorem exists_simpleCharacter_extension {ψF : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (h0 : 0 ≤ S.r) (q : S.DefiningSequenceChoice)
    (i : ℕ) : ∀ k : ℕ, i ≤ k → (k : ℤ) < S.n →
      ∀ θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail k,
      ∃ θ₁ ∈ simpleCharacters ψF S.chain S.n S.b q.tail i,
        ∀ (g : G) (hg : g ∈ simpleHGroup S.chain S.n S.b q.tail (k + 1))
          (hg₁ : g ∈ simpleHGroup S.chain S.n S.b q.tail (i + 1)), θ₁ ⟨g, hg₁⟩ = θ ⟨g, hg⟩ := by
  have hS0 := Stratum.isSimple_atDepthZero hS h0
  obtain ⟨-, -, -, hd, -⟩ := simpleCharacterRestrictionTheorem F V ψF hψ
    (S.atDepthZero (h0.trans_lt S.r_lt_n)) rfl hS0 (q.atDepthZero h0)
  intro k hik
  induction k, hik using Nat.le_induction with
  | base =>
    intro _ θ hθ
    exact ⟨θ, hθ, fun g hg hg₁ => rfl⟩
  | succ k hik ih =>
    intro hk θ hθ
    have h : simpleCharacterRestriction (S.atDepthZero (h0.trans_lt S.r_lt_n)) (q.atDepthZero h0)
        (Nat.le_succ k) '' simpleCharacters ψF S.chain S.n S.b q.tail k =
        simpleCharacters ψF S.chain S.n S.b q.tail (k + 1) :=
      hd k (by change (k : ℤ) + 1 < S.n; push_cast at hk; omega)
    rw [← h] at hθ
    obtain ⟨θ₂, hθ₂, rfl⟩ := hθ
    obtain ⟨θ₁, hθ₁, hagree⟩ := ih (by push_cast at hk; omega) θ₂ hθ₂
    refine ⟨θ₁, hθ₁, fun g hg hg₁ => ?_⟩
    rw [hagree g (simpleHGroup_antitone _ _ _ _ (Nat.le_succ _) hg) hg₁]
    rfl

/-- **BK93 (3.6.1) with (3.3.21).** Let `[𝔄, n, j + 1, β]` and `[𝔄', n', m', β]` be simple with
`m'/e(𝔄') < (j + 1)/e(𝔄)`. Every `θ ∈ C(𝔄, j, β)` agrees on `H^{j+1}(β, 𝔄) ∩ H^{m'+1}(β, 𝔄')`
with some `θ' ∈ C(𝔄', m', β)`. -/
theorem exists_simpleCharacter_transfer_of_lt {ψF : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (q : S.DefiningSequenceChoice) (j : ℕ)
    (hr : S.r = (j : ℤ) + 1) {θ : simpleHGroup S.chain S.n S.b q.tail (j + 1) →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail j)
    (T : Stratum 𝒪[F] F V) (hT : T.IsSimple) (hb : T.b = S.b) (m' : ℕ) (hTr : T.r = m')
    (q' : T.DefiningSequenceChoice)
    (hdepth : (m' : ℤ) * S.chain.period < S.r * T.chain.period) :
    ∃ θ' ∈ simpleCharacters ψF T.chain T.n T.b q'.tail m',
      ∀ (g : G) (h₁ : g ∈ simpleHGroup S.chain S.n S.b q.tail (j + 1))
        (h₂ : g ∈ simpleHGroup T.chain T.n T.b q'.tail (m' + 1)), θ' ⟨g, h₂⟩ = θ ⟨g, h₁⟩ := by
  have h0 : (0 : ℤ) ≤ S.r := by rw [hr]; positivity
  obtain ⟨he, hSe⟩ := elementRamification_period_factorization S.chain S.b hS.1.1.fst hS.1.1.snd
  obtain ⟨-, hTe⟩ := elementRamification_period_factorization T.chain T.b hT.1.1.fst hT.1.1.snd
  rw [hb] at hTe
  set e := elementRamificationIndex F S.b with he_def
  set e₁ := S.chain.period / e with he₁
  set e₂ := T.chain.period / e with he₂
  have he₁pos : 0 < e₁ := by
    rcases Nat.eq_zero_or_pos e₁ with h | h
    · have := S.chain.period_pos; rw [hSe, h, mul_zero] at this; omega
    · exact h
  have he₂pos : 0 < e₂ := by
    rcases Nat.eq_zero_or_pos e₂ with h | h
    · have := T.chain.period_pos; rw [hTe, h, mul_zero] at this; omega
    · exact h
  set k' := m' / e₂ with hk'
  -- `e₁ k' ≤ j`
  have hk'j : e₁ * k' ≤ j := by
    have h1 : m' * e₁ < (j + 1) * e₂ := by
      have h := hdepth
      rw [hr, hSe, hTe] at h
      have h' : ((m' * e₁ : ℕ) : ℤ) * e < (((j + 1) * e₂ : ℕ) : ℤ) * e := by
        push_cast at h ⊢; nlinarith
      have h'' := lt_of_mul_lt_mul_right h' (by positivity)
      exact_mod_cast h''
    have h2 : k' * e₂ ≤ m' := Nat.div_mul_le_self m' e₂
    have h3 : k' * e₂ * e₁ < (j + 1) * e₂ :=
      lt_of_le_of_lt (Nat.mul_le_mul_right e₁ h2) h1
    have h4 : (e₁ * k') * e₂ < (j + 1) * e₂ := by
      calc (e₁ * k') * e₂ = k' * e₂ * e₁ := by ring
        _ < (j + 1) * e₂ := h3
    have h5 := lt_of_mul_lt_mul_right h4
    omega
  obtain ⟨t, ht⟩ : ∃ t, t = e₁ * k' := ⟨_, rfl⟩
  rw [← ht] at hk'j
  set j₁ := min j (t + e₁ - 1) with hj₁
  have hj₁j : j₁ ≤ j := min_le_left _ _
  have hj₁t : t ≤ j₁ := le_min hk'j (by omega)
  have hj₁t' : j₁ ≤ t + e₁ - 1 := min_le_right _ _
  have hj₁div : j₁ / e₁ = k' := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm, ← ht]; exact hj₁t
    · rw [Nat.add_mul, one_mul, mul_comm, ← ht]
      omega
  -- extend `θ` to `C(𝔄, j₁, β)`
  obtain ⟨θ₁, hθ₁, hθ₁θ⟩ := exists_simpleCharacter_extension hψ S hS h0 q j₁ j hj₁j
    (by have := S.r_lt_n; omega) θ hθ
  -- transfer
  have hj₁r : ((j₁ : ℕ) : ℤ) ≤ S.r := by rw [hr]; omega
  have hTrans := simpleCharacterTransferReduction pureStratumSimpleApproximation
    simpleStratumGroupProperties simpleCharacterRestrictionTheorem simpleCharacterChoice
    F V ψF hψ (S.lowerIndex j₁ hj₁r) T j₁ m' hb.symm rfl hTr (hS.lowerIndex hj₁r) hT
    (q.lowerIndex hj₁r) q' (by
      change j₁ / (S.chain.period / elementRamificationIndex F S.b) =
        m' / (T.chain.period / elementRamificationIndex F S.b)
      rw [← he_def, ← he₁, ← he₂, hj₁div])
  rw [q.lowerIndex_tail hj₁r] at hTrans
  obtain ⟨θ', ⟨hθ', hagree⟩, -⟩ := hTrans θ₁ hθ₁
  refine ⟨θ', hθ', fun g h₁ h₂ => ?_⟩
  have hg₁ : g ∈ simpleHGroup S.chain S.n S.b q.tail (j₁ + 1) :=
    simpleHGroup_antitone _ _ _ _ (by omega) h₁
  obtain ⟨h₁', h₂', h⟩ := hagree ⟨g, ⟨hg₁, h₂⟩⟩
  rw [mul_one] at h
  apply Units.ext
  refine Eq.trans ?_ (congrArg Units.val (hθ₁θ g h₁ hg₁))
  exact h.symm

end Characters

section Representations

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "Aut" => (Module.End F (Fin n → F))ˣ

omit [IsNonarchimedeanLocalField F] in
/-- The value of `θ ψ_c` at `h ∈ H^{j+1}(β, 𝔄)` is `θ(h) ψ_A(c (h − 1))`. -/
theorem traceTwistedCharacter_apply [IsNonarchimedeanLocalField F] (ψF : AddChar F ℂ)
    (hψ : IsBKAdditiveCharacter ψF) (S : Stratum 𝒪[F] F (Fin n → F))
    (q : S.DefiningSequenceChoice) (j : ℕ)
    (θ : simpleHGroup S.chain S.n S.b q.tail (j + 1) →* ℂˣ)
    (c : S.chain.endFiltration (-((j + 1 : ℕ) : ℤ)))
    (h : simpleHGroup S.chain S.n S.b q.tail (j + 1)) :
    (traceTwistedCharacter ψF hψ S q j θ c h : ℂ) =
      (θ h : ℂ) * elementCharacter (traceCharacter ψF) c (h : Aut) := by
  simp only [traceTwistedCharacter, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply]
  rw [filtrationTraceCharacter_apply]
  rfl

/-- **BK93 (8.1.12) with (1.4.10).** Let `[𝔄, n, j + 1, β]` be simple, `θ ∈ C(𝔄, j, β)`, and
`c, c' ∈ 𝔓^{-(j+1)}` with `s(c) = s(c')` for a tame corestriction `s` relative to `F[β]`. If
`π` contains `θ ψ_c` on `H^{j+1}(β, 𝔄)`, then `π` contains `θ ψ_{c'}`. -/
theorem containsAutCharacter_traceTwistedCharacter_of_corestriction_eq
    {ψF : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψF) (S : Stratum 𝒪[F] F (Fin n → F))
    (hS : S.IsSimple) (q : S.DefiningSequenceChoice) (j : ℕ) (hr : S.r = (j : ℤ) + 1)
    {θ : simpleHGroup S.chain S.n S.b q.tail (j + 1) →* ℂˣ}
    (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail j)
    {E : Type*} [Field E] [Algebra F E] [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
    {βE : E} (hβES : subfieldEmbedding F E (Fin n → F) βE = S.b)
    (hβE : Algebra.adjoin F ({βE} : Set E) = ⊤) (s : TameCorestriction 𝒪[F] F E (Fin n → F))
    (c c' : S.chain.endFiltration (-((j + 1 : ℕ) : ℤ)))
    (hscc : s (c : Module.End F (Fin n → F)) = s (c' : Module.End F (Fin n → F)))
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F))
    (hc : ContainsAutCharacter π (traceTwistedCharacter ψF hψ S q j θ c)) :
    ContainsAutCharacter π (traceTwistedCharacter ψF hψ S q j θ c') := by
  have h0 : (0 : ℤ) ≤ S.r := by rw [hr]; positivity
  have hS0 := Stratum.isSimple_atDepthZero hS h0
  have hcrit : (((j + 1 : ℕ) : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b := by
    have := hS.lt_simpleCriticalDepth
    rw [hr] at this
    exact_mod_cast this
  obtain ⟨g, hgN, hg⟩ := SplitBlocks.exists_conj_twist_character
    (S.atDepthZero (h0.trans_lt S.r_lt_n)) rfl hS0 (q.atDepthZero h0) j
    (by have := S.r_lt_n; change (j : ℤ) + 1 < S.n; omega) hcrit hψ hθ hβES hβE s c.2 c'.2
    (by rw [map_sub, hscc, sub_self])
  obtain ⟨v, hv0, hv⟩ := hc
  let toG : Aut →* GeneralLinear n F := Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom
  have htoG : ∀ x : Aut, toG x = Matrix.GeneralLinearGroup.toLin.symm x := fun _ => rfl
  refine ⟨π.representation (toG g⁻¹) v, ?_, fun h => ?_⟩
  · intro h0'
    apply hv0
    have := congrArg (π.representation (toG g)) h0'
    rwa [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      Module.End.one_apply, map_zero] at this
  · have hgh : g * (h : Aut) * g⁻¹ ∈ simpleHGroup S.chain S.n S.b q.tail (j + 1) :=
      (Subgroup.mem_normalizer_iff.1 hgN h).1 h.2
    have hvg := hv ⟨_, hgh⟩
    have key := hg h hgh
    have hconj : toG (h : Aut) * toG g⁻¹ = toG g⁻¹ * toG (g * h * g⁻¹) := by
      simp only [← map_mul]; congr 1; group
    rw [← htoG, ← Module.End.mul_apply, ← map_mul, hconj, map_mul, Module.End.mul_apply]
    change π.representation (toG g⁻¹)
      (π.representation (Matrix.GeneralLinearGroup.toLin.symm
        (((⟨_, hgh⟩ : simpleHGroup S.chain S.n S.b q.tail (j + 1))) : Aut)) v) = _
    rw [hvg, map_smul, traceTwistedCharacter_apply, traceTwistedCharacter_apply]
    congr 1

end Representations

section Main

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **BK93 (8.1.10)–(8.1.13), from (8.1.7).** `NonfundamentalDerivedCharacterStatement` follows
from `PositiveDepthCharacterPropagationStatement`. -/
theorem nonfundamentalDerivedCharacter_of_propagation
    (hProp : PositiveDepthCharacterPropagationStatement.{uF, uπ}) :
    NonfundamentalDerivedCharacterStatement.{uF, uπ} := by
  intro F _ _ _ _ n ψF hψ S hS q j hr E θ hθ c s hnf π hπ hc
  let : Field E := hS.1.1.fst.toField
  have : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  have hE := hS.1.1.snd
  obtain ⟨𝓜, m', p, hM, hp, hp', hsp, hdual, hdepth⟩ :=
    exists_chain_of_not_isFundamental S.chain hE s (j + 1) (Nat.succ_pos j) c hnf
  -- `π` contains `θ ψ_p`
  have hcp := containsAutCharacter_traceTwistedCharacter_of_corestriction_eq hψ S hS q j hr hθ
    (βE := (⟨S.b, Algebra.self_mem_adjoin_singleton F S.b⟩ : E)) (by ext v; rfl)
    (SimpleStratumLabel.adjoin_generator_eq_top S.b) s c ⟨p, hp⟩ hsp.symm π hc
  -- the simple stratum `[𝓜, n', m', β]`
  have hdepth' : (m' : ℤ) * S.chain.period < S.r * 𝓜.period := by
    rw [hr]; exact_mod_cast hdepth
  obtain ⟨n', hmn, hv, hT⟩ := exists_simpleStratum_of_normalized S hS 𝓜 hM m' hdepth'
  set T : Stratum 𝒪[F] F (Fin n → F) := ⟨𝓜, n', m', S.b, hmn, hv⟩ with hTdef
  obtain ⟨q', -, -⟩ := Stratum.exists_exact_definingSequenceChoice pureStratumSimpleApproximation
    T hT
  obtain ⟨θ', hθ', hagree⟩ := exists_simpleCharacter_transfer_of_lt hψ S hS q j hr hθ T hT rfl
    m' rfl q' hdepth'
  refine ⟨T, ⟨hT, by positivity, q', θ', hθ', ?_⟩, ?_⟩
  · refine hProp F n ψF hψ S hS q j hr θ hθ ⟨p, hp⟩ π hπ hcp
      (simpleHGroup T.chain T.n T.b q'.tail (m' + 1)) ?_ θ' ?_
    · intro g hg
      have h1 := simpleHGroup_le_unitFiltration T.chain T.n T.b q'.tail (m' + 1) hg
      apply SplitBlocks.mem_unitFiltration_of_sub_one_mem S.chain (Nat.succ_pos j)
      have h2 := hdual h1.2.2
      exact_mod_cast h2
    · intro g hg
      apply Units.ext
      rw [traceTwistedCharacter_apply]
      have hψp : elementCharacter (traceCharacter ψF) p (g : (Module.End F (Fin n → F))ˣ) = 1 := by
        rw [elementCharacter_apply]
        apply SplitBlocks.traceCharacter_eq_one 𝓜 hψ
        have h1 := (simpleHGroup_le_unitFiltration T.chain T.n T.b q'.tail (m' + 1) g.2).2.2
        have h2 := 𝓜.mul_mem_endFiltration hp' h1
        simpa only [show -(m' : ℤ) + ((m' + 1 : ℕ) : ℤ) = 1 by push_cast; ring] using h2
      rw [hψp, mul_one, hagree g hg g.2]
  · change ((m' : ℕ) : ℤ) * (S.chain.period : ℤ) < S.r * (𝓜.period : ℤ)
    exact hdepth'

/-- **BK93 (8.1.10)–(8.1.13).** For a simple stratum `[𝔄, n, m, β]` with `m ≥ 1`,
`θ ∈ C(𝔄, m − 1, β)`, `c ∈ 𝔓^{-m}` and a tame corestriction `s` with `[𝔅, m, m − 1, s(c)]` not
fundamental, an irreducible smooth representation containing `θ ψ_c` contains a simple character
of a simple stratum `[𝔄', n', m', β]` with `m'/e(𝔄') < m/e(𝔄)`. -/
theorem nonfundamentalDerivedCharacterByPropagation : NonfundamentalDerivedCharacterStatement.{uF, uπ} :=
  nonfundamentalDerivedCharacter_of_propagation positiveDepthCharacterPropagation

end Main

end Langlands.BushnellKutzko
