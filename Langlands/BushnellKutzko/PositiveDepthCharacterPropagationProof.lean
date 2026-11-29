import Langlands.BushnellKutzko.PositiveDepthCharacterStepReduction
import Langlands.BushnellKutzko.HeisenbergCharacterPropagation
import Langlands.BushnellKutzko.SimpleCharacterUnitIntertwining
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterForwardRestriction
import Langlands.BushnellKutzko.TerminalSimpleCharacter
import Langlands.BushnellKutzko.StratumExistence
import Langlands.BushnellKutzko.HeisenbergRepresentation

/-! # BK93 (8.1.7) for characters -/

noncomputable section

open ValuativeRel
open scoped commutatorElement

namespace Langlands.BushnellKutzko

universe uF uπ

/-- **BK93 (8.1.7)**, for characters: an irreducible smooth representation containing
`ϑ = θ ψ_c` on `H^m(β, 𝔄)` contains every character of a subgroup of `U^m(𝔄)` that agrees
with `ϑ` on its intersection with `H^m(β, 𝔄)`. -/
theorem positiveDepthCharacterPropagation :
    PositiveDepthCharacterPropagationStatement.{uF, uπ} := by
  intro F _ _ _ _ n ψF hψ S hS q j hr θ hθ c π _ hπ K hKU χ hχ
  obtain ⟨v, hv0, hv⟩ := hπ
  have hr0 : 0 ≤ S.r := by omega
  let S₀ := S.atDepthZero (hr0.trans_lt S.r_lt_n)
  let q₀ : S₀.DefiningSequenceChoice := q.atDepthZero hr0
  have hS₀ : S₀.IsSimple := Stratum.isSimple_atDepthZero hS hr0
  have hjn : ((j + 1 : ℕ) : ℤ) < S.n := by
    have := S.r_lt_n
    push_cast
    omega
  have hjc : (((j + 1 : ℕ) : ℤ) : WithTop ℤ) < simpleCriticalDepth S.chain S.b := by
    have h2 := hS.2
    rw [hr] at h2
    have := simpleCriticalDepth_gt_of_criticalExponent_lt (r := (j : ℤ) + 1) h2
    rwa [Nat.cast_add_one]
  -- The groups and characters.
  let Aut := (Module.End F (Fin n → F))ˣ
  let H := simpleHGroup S.chain S.n S.b q.tail (j + 1)
  let J := simpleJGroup S.chain S.n S.b q.tail (j + 1)
  let U := S.chain.unitFiltration (j + 1)
  let ϑ := traceTwistedCharacter ψF hψ S q j θ c
  let ψc := filtrationTraceCharacter S.chain ψF hψ (Nat.succ_pos j) c.2
  have hHU : H ≤ U := simpleHGroup_le_unitFiltration _ _ _ _ _
  have hJU : J ≤ U := simpleJGroup_le_unitFiltration _ _ _ _ _
  have hϑ : ∀ h : H, ϑ h = θ h * ψc ⟨h, hHU h.2⟩ := fun _ => rfl
  have hψc : ∀ x : U, (x : Aut) ∈ S.chain.unitFiltration (j + 2) → ψc x = 1 :=
    fun x hx => filtrationTraceCharacter_eq_one S.chain ψF hψ (Nat.succ_pos j) c.2 x hx
  -- `ϑ` agrees with `θ` on commutators of `U^m(𝔄)`.
  have hcomm : ∀ x ∈ U, ∀ y ∈ U, ⁅x, y⁆ ∈ S.chain.unitFiltration (j + 2) := by
    intro x hx y hy
    exact S.chain.unitFiltration_antitone (by omega)
      (S.chain.commutatorElement_mem_unitFiltration hx hy)
  have hϑcomm : ∀ x ∈ U, ∀ y ∈ U, ∀ hm : ⁅x, y⁆ ∈ H, ϑ ⟨_, hm⟩ = θ ⟨_, hm⟩ := by
    intro x hx y hy hm
    rw [hϑ, hψc _ (hcomm x hx y hy), mul_one]
  -- The commutator pairing on `J^m / H^m`.
  obtain ⟨hHJ, hN, B, hB, -, hBnd⟩ :=
    simpleCharacterPairing F (Fin n → F) ψF hψ S₀ rfl hS₀ q₀ j hjn.le
      (le_of_lt hjc) θ hθ
  let N := H.comap J.subtype
  have : N.Normal := hN
  let π₀ : J →* J ⧸ N := QuotientGroup.mk' N
  let B' : J ⧸ N →* (J ⧸ N →* ℂˣ) := B
  have hB' : ∀ x y : J, ∃ hc : ⁅(x : Aut), (y : Aut)⁆ ∈ H, B' (π₀ x) (π₀ y) = θ ⟨_, hc⟩ := hB
  have hBnd' : ∀ x : J ⧸ N, (∀ y : J ⧸ N, B' x y = 1) → x = 1 := hBnd
  have hmk : ∀ x : J, π₀ x = 1 ↔ (x : Aut) ∈ H := fun x =>
    (QuotientGroup.eq_one_iff x).trans Subgroup.mem_comap
  -- Deep units.
  obtain ⟨k₀, hk₀, hdeep⟩ :=
    simpleCharacter_trivial_on_deep_units S.chain S.n hψ S.b q.tail j hθ
  let k := k₀ + j + 1
  have hkU : S.chain.unitFiltration k ≤ U := S.chain.unitFiltration_antitone (by omega)
  have hNH : S.chain.unitFiltration k ≤ H := fun x hx =>
    (hdeep x (S.chain.unitFiltration_antitone (by omega) hx)).1
  have hfin : ((S.chain.unitFiltration k).subgroupOf U).FiniteIndex := by
    have h1 := (S.chain.unitFiltration_finiteIndex_in_one (k₀ + j)).index_ne_zero
    have he := Subgroup.relIndex_mul_relIndex (S.chain.unitFiltration k) U
      (S.chain.unitFiltration 1) hkU (S.chain.unitFiltration_antitone (by omega))
    refine ⟨?_⟩
    change (S.chain.unitFiltration k).relIndex U ≠ 0
    intro h0
    apply h1
    change (S.chain.unitFiltration k).relIndex (S.chain.unitFiltration 1) = 0
    rw [← he, h0, zero_mul]
  let toG : Aut →* GeneralLinear n F := Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom
  let ρ : Representation ℂ Aut π := π.representation.comp toG
  obtain ⟨w, hw0, hw⟩ := CharacterPropagation.exists_eigenvector_of_le (Γ := Aut)
    (U := U) (N := S.chain.unitFiltration k) (H := H) (J := J) (K := K)
    hNH hHJ hJU hKU
    (fun u hu x hx => by
      have := S.chain.inv_mul_mul_mem_unitFiltration
        (S.chain.unitFiltration_antitone (Nat.zero_le _) (inv_mem hu)) hx
      rwa [inv_inv] at this)
    ϑ
    (fun x hx => by
      rw [hϑ]
      obtain ⟨hx', hθx⟩ := hdeep x (S.chain.unitFiltration_antitone (by omega) hx)
      rw [show (⟨x, hNH hx⟩ : H) = ⟨x, hx'⟩ from rfl, hθx, one_mul]
      exact hψc _ (S.chain.unitFiltration_antitone (by omega) hx))
    (fun y hy h => by
      obtain ⟨hc, hBc⟩ := hB' ⟨y, hy⟩ ⟨h, hHJ h.2⟩
      have h1 : π₀ (⟨h, hHJ h.2⟩ : J) = 1 := (hmk _).mpr h.2
      rw [h1, map_one] at hBc
      have hc' : ⁅y, (h : Aut)⁆ ∈ H := hc
      have hBc' : θ ⟨_, hc'⟩ = 1 := hBc.symm
      have he : y * (h : Aut) * y⁻¹ = ⁅y, (h : Aut)⁆ * h := by
        rw [commutatorElement_def, inv_mul_cancel_right]
      have hm : y * (h : Aut) * y⁻¹ ∈ H := he ▸ mul_mem hc' h.2
      refine ⟨hm, ?_⟩
      have he' : (⟨_, hm⟩ : H) = ⟨_, hc'⟩ * h := Subtype.ext he
      rw [he', map_mul, hϑcomm y (hJU hy) h (hHU h.2) hc', hBc', one_mul])
    (fun x hx hxH => by
      have hne : π₀ (⟨x, hx⟩ : J) ≠ 1 := fun h1 => hxH ((hmk _).mp h1)
      have hex : ∃ y', B' (π₀ ⟨x, hx⟩) y' ≠ 1 := by
        by_contra hall
        exact hne (hBnd' _ fun y' => not_not.mp fun h => hall ⟨y', h⟩)
      obtain ⟨y', hy'⟩ := hex
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y'
      obtain ⟨hc, hBc⟩ := hB' ⟨x, hx⟩ y
      have hc' : ⁅x, (y : Aut)⁆ ∈ H := hc
      have hBc' : B' (π₀ ⟨x, hx⟩) (π₀ y) = θ ⟨_, hc'⟩ := hBc
      refine ⟨y, y.2, hc', ?_⟩
      rw [hϑcomm x (hJU hx) y (hJU y.2) hc', ← hBc']
      exact hy')
    (fun g hg hgI => by
      let θ' := θ.comp (Subgroup.inclusion
        (simpleHGroup_antitone S.chain S.n S.b q.tail (Nat.succ_le_succ (Nat.le_succ j))))
      have hθ' : θ' ∈ simpleCharacters ψF S.chain S.n S.b q.tail (j + 1) :=
        simpleCharacters_restrict_forward ψF S₀ rfl hS₀ q₀ (Nat.le_succ j) hjn hjc hθ
      have hgI' : g ∈ characterSelfIntertwining θ' := by
        intro h hh
        have hle := simpleHGroup_antitone S.chain S.n S.b q.tail
          (Nat.succ_le_succ (Nat.le_succ j))
        have e := hgI ⟨h, hle h.2⟩ (hle hh)
        rw [hϑ, hϑ, hψc _ (simpleHGroup_le_unitFiltration _ _ _ _ _ hh),
          hψc _ (simpleHGroup_le_unitFiltration _ _ _ _ _ h.2), mul_one, mul_one] at e
        exact e
      exact mem_simpleJGroup_of_mem_unitFiltration_of_mem_intertwining ψF hψ S₀ rfl hS₀ q₀
        (j + 1) hjn hjc hθ' hg hgI')
    χ hχ ρ hv0 hv
  exact ⟨w, hw0, hw⟩

end Langlands.BushnellKutzko
