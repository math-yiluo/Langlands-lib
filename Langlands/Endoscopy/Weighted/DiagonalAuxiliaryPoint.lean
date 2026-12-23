import Langlands.Endoscopy.Weighted.DiagonalMarkedJets

/-! # A free auxiliary orbit in the split marked fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n)

open scoped Classical in
/-- Change only the identity coordinate at the all-ones point. -/
def auxiliary : P.FibrePoint false :=
  ⟨(P.chart false).lift n 0 (fun σ => if σ = 1 then P.ζ else 1) (by
    intro σ
    split <;> simp [DiagonalChart.rhs, chart, zero_pow (NeZero.ne n), P.primitive.pow_eq_one]), by
    simp⟩

open scoped Classical in
theorem auxiliary_z (σ : Gal(K/k)) :
    P.auxiliary.val ((P.chart false).z n σ) = if σ = 1 then P.ζ else 1 := by
  simp [auxiliary]

open scoped Classical in
theorem move_auxiliary_z (g : Gal(K/k) × rootsOfUnity n K) (σ : Gal(K/k)) :
    (P.auxiliary.move g).val ((P.chart false).z n σ) =
      σ g.2.val.val * (if σ = g.1 then g.1 P.ζ else 1) := by
  rw [FibrePoint.move, FibrePoint.translate_apply, deck_apply, scale_z, map_mul,
    AlgHom.commutes, FibrePoint.conjugate_apply, transport_z, auxiliary_z]
  by_cases he : σ = g.1 <;> simp [inv_mul_eq_one, he, eq_comm]

omit [Finite k] in
private theorem third_index (hd : 2 < Module.finrank k K) (σ : Gal(K/k)) :
    ∃ τ : Gal(K/k), τ ≠ 1 ∧ τ ≠ σ := by
  classical
  have hl : ({1, σ} : Finset Gal(K/k)).card < (Finset.univ : Finset Gal(K/k)).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact lt_of_le_of_lt (by simpa using Finset.card_insert_le 1 ({σ} : Finset Gal(K/k))) hd
  obtain ⟨τ, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  exact ⟨τ, by simpa using ht⟩

omit [Finite k] [Finite K] [NeZero n] in
private theorem deck_eq_one (ξ : rootsOfUnity n K) (σ : Gal(K/k))
    (he : σ ξ.val.val = 1) : ξ = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact σ.injective (he.trans (map_one σ).symm)

theorem auxiliary_free (hn : 1 < n) (hd : 2 < Module.finrank k K) : P.auxiliary.Free := by
  classical
  intro g hg
  have he (σ : Gal(K/k)) := congrArg (fun o : P.FibrePoint false => o.val ((P.chart false).z n σ)) hg
  simp only [move_auxiliary_z, auxiliary_z] at he
  obtain ⟨τ, ht, ht'⟩ := third_index hd g.1
  have hξ : g.2 = 1 := deck_eq_one _ τ (by simpa [ht, ht'] using he τ)
  refine Prod.ext ?_ hξ
  change g.1 = 1
  by_contra hg'
  exact P.primitive.ne_one hn (by simpa [hξ, Ne.symm hg'] using (he 1).symm)

theorem marked_notMem_auxiliary (hn : 1 < n) (hd : 2 < Module.finrank k K) :
    P.markedPoint false ∉ P.auxiliary.orbit := by
  classical
  rintro ⟨g, hg⟩
  have he (σ : Gal(K/k)) : (P.auxiliary.move g).val ((P.chart false).z n σ) = 1 := by
    rw [hg]
    simp [markedPoint]
  simp only [move_auxiliary_z] at he
  obtain ⟨τ, _, ht⟩ := third_index hd g.1
  have hξ : g.2 = 1 := deck_eq_one _ τ (by simpa [ht] using he τ)
  have hz : g.1 P.ζ = 1 := by simpa [hξ] using he g.1
  exact P.primitive.ne_one hn (g.1.injective (hz.trans (map_one g.1).symm))

variable (k) (n)

/-- An auxiliary factor in the splitting degree can be chosen independently of the
field size. -/
theorem nonempty_multiple (p m : ℕ) [Fact p.Prime] [CharP k p] [NeZero m]
    (hp : ¬ p ∣ n) :
    Nonempty (DiagonalPencil k (FiniteField.Extension k p (n.totient * (n * m))) n) := by
  have hc : (Nat.card k).Coprime n := by
    let := ZMod.algebra k p
    rw [← FiniteField.pow_finrank_eq_natCard p k]
    exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd hp).symm
  apply nonempty k _ (NeZero.pos n)
  · rw [FiniteField.finrank_extension]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [FiniteField.natCard_extension, pow_mul]
    have h := (Nat.ModEq.pow_totient hc).pow (n * m)
    rw [one_pow] at h
    exact h.symm.dvd'

end Langlands.Endoscopy.Weighted.DiagonalPencil
