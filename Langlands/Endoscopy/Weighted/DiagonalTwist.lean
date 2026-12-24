import Langlands.Endoscopy.Weighted.UnramifiedCoordinates
import Langlands.Endoscopy.Weighted.DiagonalFibres

/-! # A cyclic diagonal pencil realizing a local unramified quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open PrimeDescent ValuativeRel

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (k K : Type u) [Field k] [Finite k] [Field K]
    [Algebra k K] [Finite K] [Algebra k (SeparableClosure F)] (n : ℕ) [NeZero n]

/-- A pencil with an expansion and a map on deck groups realizing the prescribed
arithmetic Frobenius at the twisted fibre. -/
structure DiagonalTwist where
  P : DiagonalPencil k K n
  E : UnramifiedSeries π k K
  d : rootsOfUnity n K →* Γ
  twisted : d (P.multiplier true) = π.proj E.fr
  degree : 2 < Module.finrank k K

namespace DiagonalTwist
variable {π k K n}

theorem split (T : DiagonalTwist π k K n) : T.d (T.P.multiplier false) = 1 :=
  T.d.map_one

theorem surjective (T : DiagonalTwist π k K n) : Function.Surjective T.d := by
  intro g
  obtain ⟨τ, rfl⟩ := π.surj g
  obtain ⟨m, hm, _⟩ := T.E.powers τ
  exact ⟨T.P.multiplier true ^ m, by rw [map_pow, T.twisted, hm]⟩

omit [Finite Γ] in
private theorem exists_map (P : DiagonalPencil k K n) (g : Γ) (hd : Nat.card Γ ∣ n) :
    ∃ d : rootsOfUnity n K →* Γ, d (P.multiplier true) = g := by
  let ξ := P.multiplier true
  have ho : orderOf ξ = n := by
    refine Eq.trans ?_ P.primitive.eq_orderOf.symm
    rw [← P.primitive.val_toRootsOfUnity_coe, orderOf_units, Subgroup.orderOf_coe]
    rfl
  have he (x : rootsOfUnity n K) : ∃ i : ℕ, ξ ^ i = x := by
    obtain ⟨i, _, hi⟩ := P.primitive.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n x.val).mp x.property)
    exact ⟨i, Subtype.ext (Units.ext (by rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]; exact hi))⟩
  choose a ha using he
  have hg : g ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans hd)
  have h (x : rootsOfUnity n K) (i : ℕ) (hi : ξ ^ i = x) : g ^ a x = g ^ i := by
    apply pow_eq_pow_of_modEq _ hg
    rw [← ho, ← pow_eq_pow_iff_modEq, ha, hi]
  refine ⟨{ toFun := fun x => g ^ a x
            map_one' := (h 1 0 (pow_zero ξ)).trans (pow_zero g)
            map_mul' := fun x y => by
              rw [← pow_add]
              apply h
              rw [pow_add, ha, ha] }, (h ξ 1 (pow_one ξ)).trans (pow_one g)⟩

private theorem pencil (p : ℕ) [Fact p.Prime] [CharP k p] (hp : ¬ p ∣ n)
    (hm : n.totient * n * 3 ∣ Module.finrank k K) : Nonempty (DiagonalPencil k K n) := by
  have hc : (Nat.card k).Coprime n := by
    let := ZMod.algebra k p
    rw [← FiniteField.pow_finrank_eq_natCard p k]
    exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd hp).symm
  have hh := (dvd_mul_right (n.totient * n) 3).trans hm
  apply DiagonalPencil.nonempty k K (NeZero.pos n) ((dvd_mul_left _ _).trans hh)
  obtain ⟨j, hj⟩ := (dvd_mul_right n.totient n).trans hh
  rw [Module.natCard_eq_pow_finrank (K := k) (V := K), hj, pow_mul]
  have h := (Nat.ModEq.pow_totient hc).pow j
  rw [one_pow] at h
  exact h.symm.dvd'

private theorem of_series (E : UnramifiedSeries π k K) (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : ¬ p ∣ n) (hd : Nat.card Γ ∣ n) {r : ℕ}
    (hr : Nat.card K = Nat.card k ^ r) (hm : n.totient * n * 3 ∣ r) :
    Nonempty (DiagonalTwist π k K n) := by
  have hq : 1 < Nat.card k := by
    have : 0 < Nat.card k - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
    omega
  have heq : Module.finrank k K = r :=
    Nat.pow_right_injective hq ((Module.natCard_eq_pow_finrank (K := k) (V := K)).symm.trans hr)
  rw [← heq] at hm
  obtain ⟨P⟩ := pencil (k := k) (K := K) p hp hm
  obtain ⟨d, he⟩ := exists_map P (π.proj E.fr) hd
  exact ⟨P, E, d, he, Nat.le_of_dvd (Module.finrank_pos) ((dvd_mul_left 3 _).trans hm)⟩

variable (π)

theorem exists_twist (p : ℕ) [Fact p.Prime] [CharP F p] (hp : ¬ p ∣ n)
    (hd : Nat.card Γ ∣ n) :
    ∃ (Q : UnramifiedStage F) (_ : Algebra 𝓀[F] F) (_ : Algebra 𝓀[F] (SeparableClosure F))
      (_ : IsScalarTower 𝓀[F] F (SeparableClosure F)) (_ : Algebra 𝓀[F] 𝓀[Q.K]),
      Nonempty (DiagonalTwist π 𝓀[F] 𝓀[Q.K] n) := by
  obtain ⟨Q, h, hm⟩ := UnramifiedStage.exists_covering π (n.totient * n * 3) (NeZero.pos _)
  obtain ⟨_, _, _, _, ⟨E⟩⟩ := h.exists_series p
  have : CharP 𝓀[F] p := (algebraMap 𝓀[F] F).charP (algebraMap 𝓀[F] F).injective p
  exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance,
    of_series E p hp hd Q.residue hm⟩

/-- A prime-to-characteristic multiple of the group order greater than one,
including for a trivial quotient. -/
theorem degree_choice (p : ℕ) [Fact p.Prime] (hg : ¬ p ∣ Nat.card Γ) :
    1 < (p + 1) * Nat.card Γ ∧ ¬ p ∣ (p + 1) * Nat.card Γ ∧ Nat.card Γ ∣ (p + 1) * Nat.card Γ := by
  have hp : p.Prime := Fact.out
  refine ⟨lt_of_lt_of_le (Nat.succ_lt_succ hp.pos) (Nat.le_mul_of_pos_right _ Nat.card_pos),
    fun h => ?_, dvd_mul_left _ _⟩
  exact hp.not_dvd_one (Nat.dvd_add_self_left.mp ((hp.dvd_mul.mp h).resolve_right hg))

end DiagonalTwist
end Langlands.Endoscopy.Weighted
