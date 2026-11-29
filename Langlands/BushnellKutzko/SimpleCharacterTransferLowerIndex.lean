import Langlands.BushnellKutzko.SimpleCharacterTransferReduction
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof

/-! # Matching simple characters at a lower normalized index -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

universe uF uV

local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q)

/-- The (3.6.1) transfer and the (3.3.21) restriction image give a matching
simple character under the index comparison used in BK93 (8.1.11) and (8.1.15). -/
def SimpleCharacterTransferLowerIndexStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : Type uV) [AddCommGroup V] [Module F V]
    (ψF : AddChar F ℂ), IsBKAdditiveCharacter ψF →
    ∀ (S T : Stratum 𝒪[F] F V) (a b : ℕ), S.b = T.b →
      (a : ℤ) ≤ S.r → T.r = (b : ℤ) → S.IsSimple → T.IsSimple →
      b * S.chain.period < (a + 1) * T.chain.period →
      ∀ (q : S.DefiningSequenceChoice) (q' : T.DefiningSequenceChoice),
      ∀ θ ∈ C[ψF,S,q] a, ∃ θ' ∈ C[ψF,T,q'] b,
        characterAgreesOn (H[S,q] (a + 1) ⊓ H[T,q'] (b + 1)) θ θ' (fun _ => 1)

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

private theorem exists_simpleCharacter_of_restriction (ψF : AddChar F ℂ)
    (hψ : IsBKAdditiveCharacter ψF) (S : Stratum 𝒪[F] F V) (hS₀ : S.r = 0)
    (hS : S.IsSimple) (q : S.DefiningSequenceChoice) {i a : ℕ} (hia : i ≤ a)
    (han : (a : ℤ) < S.n) {θ : H[S,q] (a + 1) →* ℂˣ} (hθ : θ ∈ C[ψF,S,q] a) :
    ∃ χ ∈ C[ψF,S,q] i, simpleCharacterRestriction S q hia χ = θ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hia
  induction d with
  | zero =>
    refine ⟨θ, hθ, ?_⟩
    apply MonoidHom.ext
    intro g
    rfl
  | succ d ih =>
    have hd : (i + d : ℕ) < S.n := by omega
    have hr := (simpleCharacterRestrictionTheorem F V ψF hψ S hS₀ hS q).2.2.2.1 (i + d) (by omega)
    have hmem : θ ∈ (simpleCharacterRestriction S q (Nat.le_succ (i + d))) '' C[ψF,S,q] (i + d) :=
      hr.symm ▸ hθ
    obtain ⟨χ, hχ, hres⟩ := hmem
    obtain ⟨ξ, hξ, he⟩ := ih (hia := Nat.le_add_right _ _) hd hχ
    refine ⟨ξ, hξ, ?_⟩
    apply MonoidHom.ext
    intro g
    have hin := simpleHGroup_antitone S.chain S.n S.b q.tail (Nat.le_succ (i + d + 1))
    exact (DFunLike.congr_fun he ⟨g, hin g.2⟩).trans (DFunLike.congr_fun hres g)

private theorem lower_index_le (S T : Stratum 𝒪[F] F V) (hST : S.b = T.b)
    (hS : S.IsSimple) (hT : T.IsSimple) {a b : ℕ}
    (hcross : b * S.chain.period < (a + 1) * T.chain.period) :
    let e := elementRamificationIndex F S.b
    let d := S.chain.period / e
    0 < d ∧ d * (b / (T.chain.period / e)) ≤ a := by
  let e := elementRamificationIndex F S.b
  let d := S.chain.period / e
  let f := T.chain.period / e
  obtain ⟨_, hSperiod⟩ := elementRamification_period_factorization S.chain S.b hS.1.1.1 hS.1.1.2
  have hTfac := elementRamification_period_factorization T.chain T.b hT.1.1.1 hT.1.1.2
  rw [← hST] at hTfac
  have hs : S.chain.period = e * d := hSperiod
  have ht : T.chain.period = e * f := hTfac.2
  have hd : 0 < d := Nat.pos_of_ne_zero (fun hz => S.chain.period_pos.ne' (by simp [hs, hz]))
  have hscaled : b * d < (a + 1) * f := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    calc
      e * (b * d) = b * (e * d) := by ac_rfl
      _ = b * S.chain.period := congrArg (b * ·) hs.symm
      _ < (a + 1) * T.chain.period := hcross
      _ = (a + 1) * (e * f) := congrArg ((a + 1) * ·) ht
      _ = e * ((a + 1) * f) := by ac_rfl
  have hle : (d * (b / f)) * f ≤ b * d := by
    rw [Nat.mul_assoc, Nat.mul_comm b d]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  exact ⟨hd, Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (hle.trans_lt hscaled))⟩

set_option maxHeartbeats 1300000 in
theorem simpleCharacterTransferLowerIndex : SimpleCharacterTransferLowerIndexStatement.{uF, uV} := by
  intro F _ _ _ _ V _ _ ψF hψ S T a b hST ha hb hS hT hcross q q' θ hθ
  let e := elementRamificationIndex F S.b
  let d := S.chain.period / e
  let i := d * (b / (T.chain.period / e))
  obtain ⟨hd, hia⟩ : 0 < d ∧ i ≤ a := lower_index_le S T hST hS hT hcross
  have hr : 0 ≤ S.r := (Int.natCast_nonneg a).trans ha
  have han : (a : ℤ) < S.n := ha.trans_lt S.r_lt_n
  have hin : (i : ℤ) < S.n := (Int.ofNat_le.mpr hia).trans_lt han
  let S₀ := S.atDepthZero (hr.trans_lt S.r_lt_n)
  let q₀ := q.atDepthZero hr
  obtain ⟨χ, hχ, hres⟩ := exists_simpleCharacter_of_restriction ψF hψ S₀ rfl
    (Stratum.isSimple_atDepthZero hS hr) q₀ hia han hθ
  let Si := S.atDepth i hin
  have hSi : Si.IsSimple :=
    ⟨hS.1, hS.2.trans_le (WithBot.coe_le_coe.mpr (by
      have hie := (Int.ofNat_le.mpr hia).trans ha
      exact neg_le_neg hie))⟩
  let qi := q.reindex (S := S) (S' := Si) rfl rfl rfl hSi
  have ht : qi.tail = q.tail :=
    Stratum.DefiningSequenceChoice.reindex_tail (S := S) (S' := Si) rfl rfl rfl hSi q
  have hχi : ∃ χi ∈ C[ψF,Si,qi] i, characterAgreesOn (H[S,q] (i + 1)) χ χi (fun _ => 1) := by
    change ∃ χi ∈ simpleCharacters ψF S.chain S.n S.b qi.tail i,
      characterAgreesOn (H[S,q] (i + 1)) χ χi (fun _ => 1)
    rw [ht]
    exact ⟨χ, hχ, fun g => ⟨g.2, g.2, by rw [mul_one]; rfl⟩⟩
  obtain ⟨χi, hχi, hχval⟩ := hχi
  have hiEq : i / d = b / (T.chain.period / e) := Nat.mul_div_cancel_left _ hd
  have htransfer := simpleCharacterTransferReduction pureStratumSimpleApproximation simpleStratumGroupProperties
    simpleCharacterRestrictionTheorem simpleCharacterChoice
  obtain ⟨θ', ⟨hθ', hval⟩, _⟩ := htransfer F V ψF hψ Si T i b hST rfl hb hSi hT qi q' hiEq χi hχi
  refine ⟨θ', hθ', fun g => ?_⟩
  have hg := simpleHGroup_antitone S.chain S.n S.b q.tail (Nat.succ_le_succ hia) g.2.1
  obtain ⟨_, hgi, hχg⟩ := hχval ⟨g, hg⟩
  obtain ⟨_, _, hθg⟩ := hval ⟨g, hgi, g.2.2⟩
  have hresg := DFunLike.congr_fun hres ⟨g, g.2.1⟩
  refine ⟨g.2.1, g.2.2, ?_⟩
  simp only [mul_one] at hχg hθg ⊢
  exact (congrArg Units.val hresg).symm.trans (hχg.trans hθg)

end Langlands.BushnellKutzko
