import Langlands.Endoscopy.GenericIntertwining.BlockHolomorphicEntry
import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue

/-! # Evaluating normalized operators at regular parameters -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
  {π : Λ → Representation ℂ M V} {P Q : LeviParabolic M} {s₀ : Λ}

/-- Analytic scalar multiplication preserves holomorphy on flat sections. -/
theorem LeviParabolic.HolomorphicEntryAt.smul
    {T : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    {a : Λ → ℂ} (h : P.HolomorphicEntryAt Q K π T s₀) (ha : AnalyticAt ℂ a s₀) :
    P.HolomorphicEntryAt Q K π (fun s => a s • T s) s₀ := by
  intro F hF
  obtain ⟨n, b, B, hb, hB, he⟩ := h F hF
  refine ⟨n, fun i s => a s * b i s, B, fun i => ha.mul (hb i), hB, ?_⟩
  filter_upwards [he] with s hs
  change a s • T s (F s) = _
  simp only [hs, Finset.smul_sum, smul_smul]

namespace SameLeviFamily

/-- Pointwise division is regular for this pair. No condition on the reverse entry. -/
def RegularQuotientAt (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (J : ∀ s, SameLeviFamily M (π s)) (r : Λ → LeviParabolic M → LeviParabolic M → ℂ)
    (P Q : LeviParabolic M) (s₀ : Λ) : Prop :=
  P.HolomorphicEntryAt Q K π (fun s => J s P Q) s₀ ∧
    AnalyticAt ℂ (fun s => r s P Q) s₀ ∧ r s₀ P Q ≠ 0

variable {S : Set (LeviParabolic M)} {J : ∀ s, SameLeviFamily M (π s)}
  {r : Λ → LeviParabolic M → LeviParabolic M → ℂ} {R : SameLeviFamily M (π s₀)}

/-- An individual regular pair can be evaluated even if other pairs need continuation. -/
theorem IsNormalizedValue.specialize (h : IsNormalizedValue K S π J r s₀ R)
    (hP : P ∈ S) (hQ : Q ∈ S) (hf : P.HasFlatExtensions K π)
    (hK : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hr : RegularQuotientAt K π J r P Q s₀) :
    R P Q = (r s₀ P Q)⁻¹ • J s₀ P Q := by
  obtain ⟨T, ht, hv, U, hU, O, -, -, hcl, he⟩ := h
  rw [← hv P hP Q hQ]
  have hT : P.HolomorphicEntryAt Q K π (fun s => T s P Q) s₀ := ht P hP Q hQ
  apply hT.eq_of_frequently (hr.1.smul (hr.2.1.inv hr.2.2)) hf hK
  exact (mem_closure_iff_frequently.mp (hcl (mem_of_mem_nhds hU))).mono
    fun s hs => he s hs P hP Q hQ

/-- Clearing the scalar also works at a zero when it is nonzero on a dense set. -/
theorem IsNormalizedValue.smul_eq (h : IsNormalizedValue K S π J r s₀ R)
    (hP : P ∈ S) (hQ : Q ∈ S) (hf : P.HasFlatExtensions K π)
    (hK : ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k)
    (hJ : P.HolomorphicEntryAt Q K π (fun s => J s P Q) s₀)
    (ha : AnalyticAt ℂ (fun s => r s P Q) s₀) (hd : Dense {s | r s P Q ≠ 0}) :
    r s₀ P Q • R P Q = J s₀ P Q := by
  obtain ⟨T, ht, hv, U, hU, O, ho, -, hcl, he⟩ := h
  rw [← hv P hP Q hQ]
  have hT : P.HolomorphicEntryAt Q K π (fun s => T s P Q) s₀ := ht P hP Q hQ
  apply (hT.smul ha).eq_of_frequently hJ hf hK
  have hc : s₀ ∈ closure (O ∩ {s | r s P Q ≠ 0}) :=
    mem_closure_inter_of_subset_closure hU hU ho hcl (fun s _ => hd s)
  exact (mem_closure_iff_frequently.mp hc).mono fun s hs => by
    rw [he s hs.1 P hP Q hQ, smul_smul, mul_inv_cancel₀ hs.2, one_smul]

/-- If every quotient is regular, the literal quotient witnesses existence and
the chosen value is a normalized value. No finiteness of `S` is needed. -/
theorem isNormalizedValue_of_regular
    (hr : ∀ P ∈ S, ∀ Q ∈ S, RegularQuotientAt K π J r P Q s₀) :
    IsNormalizedValue K S π J r s₀ (normalizedValue K S π J r s₀) := by
  classical
  let T : ∀ s, SameLeviFamily M (π s) := fun s P Q => (r s P Q)⁻¹ • J s P Q
  have hex : ∃ R, IsNormalizedValue K S π J r s₀ R := by
    refine ⟨T s₀, T, ?_, fun _ _ _ _ => rfl, Set.univ, univ_mem, Set.univ, isOpen_univ,
      Set.Subset.rfl, subset_closure, fun _ _ _ _ _ _ => rfl⟩
    intro P hP Q hQ
    obtain ⟨hJ, ha, hn⟩ := hr P hP Q hQ
    exact hJ.smul (ha.inv hn)
  rw [normalizedValue, dite_eq_left hex]
  obtain ⟨B, hb, hv, ho⟩ := hex.choose_spec
  refine ⟨B, hb, ?_, ho⟩
  intro P hP Q hQ
  rw [hv P hP Q hQ, extendByZero, ite_eq_left ⟨hP, hQ⟩]

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
