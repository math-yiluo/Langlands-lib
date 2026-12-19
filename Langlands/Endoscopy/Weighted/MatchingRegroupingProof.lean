import Langlands.Endoscopy.Weighted.MatchingRegrouping
import Langlands.Endoscopy.Weighted.MatchingFibresCount

/-! # Proof of the regrouping of the transferred regular sum

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153,
formula (2). The sum over the representatives of the matching `M`-conjugacy
classes is regrouped by classes; the weights of the members of one class add
up to `1` by the second identity of the fibre count
`matchingFibreStatement_holds`.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w t s

open MatchingFibresCount in
/-- W4 §5.4, p. 153, formula (2). -/
theorem matchingRegroupingStatement_holds : MatchingRegroupingStatement.{u, v, w, t, s} := by
  intro G X _ B M locus R _ δ connected Δ J Y Ξ _ index ϕ I N connectedFamily surviving _ T
    hreps hD hconn hsurv hfin hloc hvan hT
  classical
  have hfib := fun p => (matchingFibreStatement_holds B M index ϕ I N connectedFamily surviving
    hD hconn hsurv p).2
  -- the summand on the right
  obtain ⟨g, hg⟩ : ∃ g : Ξ → ℂ, g = fun q =>
      ((connectedFamily q).relIndex (B.centralizer (ϕ q) ⊓ M) : ℂ) /
        (Nat.card {j // surviving j} : ℂ) * T q := ⟨_, rfl⟩
  -- each surviving member lies in the class of exactly one representative
  have step1 : ∀ q ∈ Finset.univ.filter (fun q => surviving (index q)),
      (∑ r, if B.IsConjugate M (δ r) (ϕ q) then g q else 0) = g q := by
    intro q hq
    have hqS : surviving (index q) := (Finset.mem_filter.1 hq).2
    obtain ⟨r0, hr0⟩ := hreps.covers (ϕ q) (hloc q hqS)
    rw [Finset.sum_eq_single r0]
    · simp [hr0]
    · intro r _ hr
      refine ite_eq_right_iff.2 fun h => ?_
      exact absurd (hreps.separates r r0 (isConjugate_trans B h (isConjugate_symm B hr0))) hr
    · intro h
      exact absurd (Finset.mem_univ r0) h
  -- the members in the class of a representative contribute its summand
  have step2 : ∀ r, (∑ q ∈ Finset.univ.filter (fun q => surviving (index q)),
      if B.IsConjugate M (δ r) (ϕ q) then g q else 0) =
        Δ r * J r / ((connected r).relIndex (B.centralizer (δ r)) : ℂ) := by
    intro r
    rw [← Finset.sum_filter, Finset.filter_filter]
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset Ξ, Q = Finset.univ.filter
        (fun q => surviving (index q) ∧ B.IsConjugate M (δ r) (ϕ q)) := ⟨_, rfl⟩
    rw [← hQ]
    by_cases hne : Q.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hQpos : (Q.card : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 ⟨p, hp⟩).ne'
      have hgq : ∀ q ∈ Q, g q =
          Δ r * J r / ((connected r).relIndex (B.centralizer (δ r)) : ℂ) / Q.card := by
        intro q hq
        rw [hQ, Finset.mem_filter] at hq
        obtain ⟨-, hqS, hrq⟩ := hq
        have hcard : Nat.card {q' // surviving (index q') ∧ B.IsConjugate M (ϕ q) (ϕ q')} =
            Q.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hQ]
          congr 1
          refine Finset.filter_congr fun q' _ => ?_
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, isConjugate_trans B hrq h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, isConjugate_trans B (isConjugate_symm B hrq) h2⟩
        have hc := hfib q hqS
        rw [hcard] at hc
        have hb := hfin q hqS
        have hbC : ((connectedFamily q).relIndex (B.centralizer (ϕ q) ⊓ M) : ℂ) ≠ 0 := by
          exact_mod_cast hb
        rw [hg, ← hT r q hqS hrq, ← hc]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hgq, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      have h0 : Δ r * J r = 0 := by
        refine hvan r fun q hqS hrq => hne ⟨q, ?_⟩
        rw [hQ, Finset.mem_filter]
        exact ⟨Finset.mem_univ q, hqS, hrq⟩
      rw [h0, zero_div]
  unfold transferredRegularSum
  calc ∑ r, Δ r * J r / ((connected r).relIndex (B.centralizer (δ r)) : ℂ)
      = ∑ r, ∑ q ∈ Finset.univ.filter (fun q => surviving (index q)),
          (if B.IsConjugate M (δ r) (ϕ q) then g q else 0) :=
        Finset.sum_congr rfl fun r _ => (step2 r).symm
    _ = ∑ q ∈ Finset.univ.filter (fun q => surviving (index q)),
          ∑ r, (if B.IsConjugate M (δ r) (ϕ q) then g q else 0) := Finset.sum_comm
    _ = ∑ q ∈ Finset.univ.filter (fun q => surviving (index q)), g q :=
        Finset.sum_congr rfl step1
    _ = _ := by rw [hg]

end Langlands.Endoscopy.Weighted
