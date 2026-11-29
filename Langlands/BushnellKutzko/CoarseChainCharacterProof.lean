import Langlands.BushnellKutzko.PositiveDepthCharacterStepReduction
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterTransferSequences
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterTransferReduction
import Langlands.BushnellKutzko.SubfieldPeriodOneCoarsening

/-! # The coarse-chain step of split-type existence -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

open PureApproximation

universe uF uV

section Filtration

variable {F : Type uF} [Field F] [ValuativeRel F]
  {V : Type uV} [AddCommGroup V] [Module F V]
  {L M : LatticeChain 𝒪[F] F V} {d : ℕ}

/-- A shift by `k + 1` along the chain of every `d`-th lattice forces a shift
by `k * d + 1` along the original chain. -/
private theorem coarsened_endFiltration_le (hd : 0 < d)
    (hLattice : ∀ i : ℤ, M.lattice i = L.lattice (i * (d : ℤ))) (k : ℤ) :
    M.endFiltration (k + 1) ≤ L.endFiltration (k * d + 1) := by
  intro x hx i v hv
  let a := i / (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hnonneg := Int.emod_nonneg i hd'.ne'
  have hlt := Int.emod_lt_of_pos i hd'
  have hdiv := Int.emod_add_mul_ediv i (d : ℤ)
  have hlo : a * (d : ℤ) ≤ i := by
    rw [mul_comm]
    dsimp only [a]
    omega
  have hup : i + 1 ≤ (a + 1) * (d : ℤ) := by
    rw [add_mul, one_mul, mul_comm a]
    dsimp only [a]
    omega
  have hv' : v ∈ M.lattice a := by
    rw [hLattice]
    exact L.antitone hlo hv
  have hxv := (M.mem_endFiltration.mp hx) a v hv'
  rw [hLattice] at hxv
  have htarget : i + (k * (d : ℤ) + 1) ≤ (a + (k + 1)) * (d : ℤ) := calc
    i + (k * (d : ℤ) + 1) = (i + 1) + k * (d : ℤ) := by ring
    _ ≤ (a + 1) * (d : ℤ) + k * (d : ℤ) := add_le_add_left hup _
    _ = (a + (k + 1)) * (d : ℤ) := by ring
  exact L.antitone htarget hxv

/-- The positive congruence subgroup of the coarsened chain satisfies the
same bound as its endomorphism filtration. -/
private theorem coarsened_unitFiltration_le (hd : 0 < d)
    (hLattice : ∀ i : ℤ, M.lattice i = L.lattice (i * (d : ℤ))) (k : ℕ) :
    M.unitFiltration (k + 1) ≤ L.unitFiltration (k * d + 1) := by
  intro g hg
  have hx : (g : Module.End F V) - 1 ∈ L.endFiltration ((k * d + 1 : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      coarsened_endFiltration_le hd hLattice (k : ℤ) hg.2.2
  obtain ⟨u, hu, heq⟩ := L.exists_mem_unitFiltration (n := k * d + 1) (by omega) hx
  have hug : u = g := Units.ext (by rw [heq]; abel)
  exact hug ▸ hu

end Filtration

set_option maxHeartbeats 1000000 in
/-- Coarsening the lattice chain by the common divisor of its relative period and
its character index gives the same-depth character of BK93 (8.1.5). -/
theorem coarseChainCharacter : CoarseChainCharacterStatement.{uF, uV} := by
  have hTransfer : SimpleCharacterTransferStatement.{uF, uV} :=
    simpleCharacterTransferReduction pureStratumSimpleApproximation simpleStratumGroupProperties
      simpleCharacterRestrictionTheorem simpleCharacterChoice
  intro F _ _ _ _ V _ _ ψF hψ S hS q j hj
  let := S.chain.finiteDimensional
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let B := S.chain.subfieldChain E hS.1.1.snd
  let d := Nat.gcd (j + 1) B.period
  change 1 < d → _
  intro hd θ hθ
  let e' := B.period / d
  let m' := (j + 1) / d
  have hd₀ : 0 < d := Nat.zero_lt_of_lt hd
  have he' : B.period = d * e' := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right (j + 1) B.period)]
  have hm' : d * m' = j + 1 := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left (j + 1) B.period)]
  let C := B.coarsen d e' hd₀ he'
  let L := liftChain C
  have hLattice (i : ℤ) : L.lattice i = S.chain.lattice (i * (d : ℤ)) := rfl
  have hC : C.period = e' := B.period_coarsen hd₀ he'
  have hLnorm (a : Eˣ) : subfieldUnits F E V a ∈ L.stabilizer := liftChain_normalized C a
  have hLperiod : L.period = subfieldRamificationIndex F E * e' := by
    rw [liftChain_period C, hC]
  have hSperiod : S.chain.period = subfieldRamificationIndex F E * B.period := by
    rw [← liftChain_period B]
    symm
    exact S.chain.period_unique fun i => (liftChain B).lattice_add_period i
  have hscale : S.chain.period = d * L.period := by
    rw [hSperiod, he', hLperiod]
    ring
  have hj' : S.r = ((j + 1 : ℕ) : ℤ) := by simpa only [Nat.cast_add, Nat.cast_one] using hj
  have hdepth : (m' : ℤ) * S.chain.period = S.r * L.period := by
    rw [hj', ← hm', hscale, Nat.cast_mul, Nat.cast_mul]
    ring
  have hm'pos : 0 < m' := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hm'
    omega
  have hm'lt : (m' : ℤ) < S.r := by
    rw [hj', ← hm']
    exact_mod_cast (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hd hm'pos :
      m' < d * m')
  let bE : E := elementGenerator S.b
  have hbEmb : subfieldEmbedding F E V bE = S.b :=
    subfieldEmbedding_elementGenerator S.b hS.1.1.fst
  have hb₀ : bE ≠ 0 := by
    intro h
    have hv := hS.1.2
    rw [← hbEmb, h, map_zero, S.chain.valuation_zero] at hv
    exact WithTop.top_ne_coe hv
  have hvS : S.chain.valuation (subfieldEmbedding F E V bE) = ((-S.n : ℤ) : WithTop ℤ) :=
    hbEmb.symm ▸ hS.1.2
  obtain ⟨n', hvL, hn'⟩ :=
    exists_valuation_of_normalized S.chain hS.1.1.snd L hLnorm hb₀ hvS
  have hn'lt : (m' : ℤ) < n' := by
    have hLpos : (0 : ℤ) < L.period := by exact_mod_cast L.period_pos
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg S.chain.period)
    rw [hdepth, hn']
    exact mul_lt_mul_of_pos_right S.r_lt_n hLpos
  rw [hbEmb] at hvL
  let T : Stratum 𝒪[F] F V := ⟨L, n', m', S.b, hn'lt, hvL.ge⟩
  have hkS : criticalExponent S.chain (subfieldEmbedding F E V bE) <
      ((-S.r : ℤ) : WithBot ℤ) := hbEmb.symm ▸ hS.2
  have hkT := criticalExponent_lt_of_normalized S.chain L hS.1.1.snd hLnorm
    (adjoin_elementGenerator S.b) hkS hdepth.le
  rw [hbEmb] at hkT
  have hT : T.IsSimple := ⟨⟨⟨hS.1.1.fst, hLnorm⟩, hvL⟩, hkT⟩
  obtain ⟨q', -, -⟩ := Stratum.exists_exact_definingSequenceChoice
    pureStratumSimpleApproximation T hT
  have hram : elementRamificationIndex F S.b = subfieldRamificationIndex F E := by
    rw [elementRamificationIndex, dite_eq_left hS.1.1.fst]
  have hram₀ : 0 < subfieldRamificationIndex F E := subfieldRamificationIndex_pos'
  have hrelative : (j + 1) / (S.chain.period / elementRamificationIndex F S.b) =
      m' / (L.period / elementRamificationIndex F S.b) := by
    simp only [hram, hSperiod, hLperiod, Nat.mul_div_cancel_left _ hram₀]
    rw [he', ← hm', Nat.mul_div_mul_left _ _ hd₀]
  obtain ⟨θ', ⟨hθ', hagree⟩, -⟩ :=
    hTransfer F V ψF hψ S T (j + 1) m' rfl hj' rfl hS hT q q' hrelative θ hθ
  have hH : simpleHGroup T.chain T.n T.b q'.tail (m' + 1) ≤
      S.chain.unitFiltration (j + 2) := by
    apply (simpleHGroup_le_unitFiltration _ _ _ _ _).trans
    simpa only [mul_comm m' d, hm'] using coarsened_unitFiltration_le hd₀ hLattice m'
  exact ⟨T, hT, Int.natCast_nonneg m', hm'lt, hdepth, q', θ', hθ', hH, hagree⟩

end Langlands.BushnellKutzko
