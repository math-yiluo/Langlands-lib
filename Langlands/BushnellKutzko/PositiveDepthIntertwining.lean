import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterJNormalizer
import Langlands.BushnellKutzko.SimpleCharacterLoweringSets
import Langlands.BushnellKutzko.SimpleStratumAdjointLayers

/-! # Intertwining inside a unit filtration subgroup -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

universe uF uV

local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q)

/-- The character intertwining containment used in the proof of BK93 (8.1.8).
A unit in `U^m` intertwining a character in `C(𝔄,m,β)` belongs to `J^m`. -/
def PositiveDepthIntertwiningStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : Type uV) [AddCommGroup V] [Module F V]
    (ψF : AddChar F ℂ), IsBKAdditiveCharacter ψF →
    ∀ (S : Stratum 𝒪[F] F V), S.r = 0 → S.IsSimple → ∀ (q : S.DefiningSequenceChoice) (m : ℕ),
    1 ≤ m → (m : ℤ) < S.n → ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b →
    ∀ θ ∈ C[ψF,S,q] m, ∀ g ∈ S.chain.unitFiltration m,
      g ∈ characterSelfIntertwining θ → g ∈ J[S,q] m

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_characterSuffix_of_high (ψF : AddChar F ℂ) {S T : Stratum 𝒪[F] F V}
    (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice)
    (hL : T.chain = S.chain) (hN : T.n = S.n) (htail : q.tail = T.b :: q'.tail)
    {m r : ℕ} (hcrit : criticalExponent S.chain S.b = ((-(r : ℤ) : ℤ) : WithBot ℤ))
    (hmr : m < r) (hm : r / 2 ≤ m) {θ : H[S,q] (m + 1) →* ℂˣ} (hθ : θ ∈ C[ψF,S,q] m) :
    ∃ χ ∈ C[ψF,T,q'] m, characterAgreesOn (H[S,q] (m + 1)) θ χ
      (elementCharacter (traceCharacter ψF) (S.b - T.b)) := by
  have hd := finiteCriticalDepth_of_criticalExponent_eq S.chain S.n (r : ℤ) S.b hcrit
  have hm' : (m : ℤ) < finiteCriticalDepth S.chain S.n S.b := by rw [hd]; omega
  have hhalf : (finiteCriticalDepth S.chain S.n S.b / 2).toNat = r / 2 := by rw [hd]; omega
  rw [hL, hN]
  generalize ht : q.tail = tail at θ hθ ⊢
  have ht' : tail = T.b :: q'.tail := ht.symm.trans htail
  clear ht
  subst tail
  simp only [simpleCharacters, ite_eq_left hm'] at hθ
  rw [hhalf, max_eq_left hm] at hθ
  exact hθ.2.2

private theorem characterSelfIntertwining_of_trace_twist (ψF : AddChar F ℂ)
    (hψ : IsBKAdditiveCharacter ψF) (L : LatticeChain 𝒪[F] F V)
    {H H' : Subgroup G} (hdom : H = H') {m : ℕ} (hm : 1 ≤ m)
    (hH : H ≤ L.unitFiltration (m + 1)) {δ : A} {r : ℤ}
    (hδ : δ ∈ L.endFiltration (-r)) (hr : r ≤ 2 * (m : ℤ))
    {θ : H →* ℂˣ} {χ : H' →* ℂˣ}
    (hval : characterAgreesOn H θ χ (elementCharacter (traceCharacter ψF) δ))
    {g : G} (hg : g ∈ L.unitFiltration m) (hgθ : g ∈ characterSelfIntertwining θ) :
    g ∈ characterSelfIntertwining χ := by
  subst H'
  intro u hu
  obtain ⟨_, _, h₁⟩ := hval (⟨_, hu⟩ : H)
  obtain ⟨_, _, h₂⟩ := hval u
  have he := congrArg Units.val (hgθ u hu)
  change (θ ⟨_, hu⟩ : ℂ) = (θ u : ℂ) at he
  rw [h₁, h₂, elementCharacter_conj_eq_of_depth L ψF hψ hδ hm (by omega) hg (hH u.2)] at he
  apply Units.ext
  exact mul_right_cancel₀ (elementCharacter_ne_zero ψF δ (u : G)) he

set_option maxHeartbeats 1200000 in
private theorem mem_simpleJGroup_of_intertwines
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V) (hzero : S.r = 0) (hS : S.IsSimple)
    (q : S.DefiningSequenceChoice) (m : ℕ) (hm : 1 ≤ m) (hmn : (m : ℤ) < S.n)
    (hmc : ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b)
    (θ : H[S,q] (m + 1) →* ℂˣ) (hθ : θ ∈ C[ψF,S,q] m)
    (g : G) (hg : g ∈ S.chain.unitFiltration m) (hgθ : g ∈ characterSelfIntertwining θ) :
    g ∈ J[S,q] m := by
  induction hsteps : q.steps using Nat.strong_induction_on generalizing S q with
  | h a ih =>
    by_cases hlow : 2 * (m : ℤ) ≤ finiteCriticalDepth S.chain S.n S.b
    · have heq := simpleJGroup_eq_selfIntertwining_inter simpleStratumGroupProperties
        simpleCharacterIntertwining ψF hψ S hzero hS q m hm hmn hlow θ hθ
      change g ∈ (J[S,q] m : Set G)
      rw [heq]
      exact ⟨hgθ, hg⟩
    by_cases hb : elementAlgebra S.b = ⊥
    · apply (simpleJGroup_mem_iff_of_pos S hzero hS q hm).mpr
      change (g : A) - 1 ∈ SimpleStratum.layer false S.chain S.n S.b q.tail m
      rw [SimpleStratum.layer_eq_endFiltration_of_scalar false S.chain S.n S.b q.tail m hb]
      exact hg.2.2
    obtain ⟨r, _, _, hcrit⟩ := criticalDepth_of_simple S hzero hS q hb
    rw [finiteCriticalDepth_of_criticalExponent_eq S.chain S.n (r : ℤ) S.b hcrit] at hlow
    have hmr : m < r := by
      rw [SimpleStratumLattice.simpleCriticalDepth_eq _ hcrit, WithTop.coe_lt_coe] at hmc
      exact_mod_cast hmc
    by_cases hq : q.steps = 0
    · have htail : q.tail = [] := List.length_eq_zero_iff.mp (by simp [Stratum.DefiningSequenceChoice.tail, hq])
      have hn := level_eq_of_terminal_of_criticalExponent_eq q hq hcrit
      have hcut : simpleJCutoff S.n ≤ (m : ℤ) := by rw [hn]; unfold simpleJCutoff; omega
      apply (simpleJGroup_mem_iff_of_pos S hzero hS q hm).mpr
      change (g : A) - 1 ∈ SimpleStratum.layer false S.chain S.n S.b q.tail m
      rw [htail]
      change _ ∈ SimpleStratum.lattice false S.chain S.n S.b [] ⊓ S.chain.endFiltration m
      rw [SimpleStratum.lattice_nil]
      exact ⟨Submodule.mem_sup_right (S.chain.endFiltration_antitone hcut hg.2.2), hg.2.2⟩
    obtain ⟨T, q', s, hL, hN, hzero', hT, _, hcrit', htc, hδ, htail, hshort, hH, hJ⟩ :=
      exists_simpleCharacterSuffix S hzero hS q (Nat.pos_of_ne_zero hq)
    have hrs : r = s := by exact_mod_cast neg_injective (WithBot.coe_injective (hcrit.symm.trans hcrit'))
    subst s
    have hhalf : r / 2 ≤ m := by omega
    have hD : H[S,q] (m + 1) = H[T,q'] (m + 1) := by rw [hL, hN]; exact hH m hhalf
    have hG : J[S,q] m = J[T,q'] m := by rw [hL, hN]; exact hJ m (by omega)
    obtain ⟨χ, hχ, hval⟩ := exists_characterSuffix_of_high ψF q q' hL hN htail hcrit hmr hhalf hθ
    have hgχ := characterSelfIntertwining_of_trace_twist ψF hψ S.chain hD hm
      (simpleHGroup_le_unitFiltration _ _ _ _ _) hδ (by omega) hval hg hgθ
    have hmt : ((m : ℤ) : WithTop ℤ) < simpleCriticalDepth T.chain T.b := by
      rw [hL]
      exact (WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr hmr)).trans
        (simpleCriticalDepth_gt_of_criticalExponent_lt htc)
    rw [hG]
    exact ih q'.steps (hsteps ▸ hshort) T hzero' hT q' (hN.symm ▸ hmn) hmt χ hχ (hL.symm ▸ hg) hgχ rfl

theorem positiveDepthIntertwining : PositiveDepthIntertwiningStatement.{uF, uV} := by
  intro F _ _ _ _ V _ _ ψF hψ S hzero hS q m hm hmn hmc θ hθ g hg hgθ
  exact mem_simpleJGroup_of_intertwines ψF hψ S hzero hS q m hm hmn hmc θ hθ g hg hgθ

end Langlands.BushnellKutzko
