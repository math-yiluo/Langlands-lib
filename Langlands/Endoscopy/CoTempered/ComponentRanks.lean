import Langlands.Endoscopy.CoTempered.ComponentEuler
import Langlands.Representation.Aubert.Twisted.IndexTwoCosets
import Langlands.Representation.Aubert.Twisted.IndexTwoTransport

/-! # Split center ranks in the terminal comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis
universe g r v g' i

/-- The split rank of a connected center together with the rank of its
subtorus fixed by the outside element. -/
structure CenterRanks where
  total : ℕ
  fixed : ℕ
  le : fixed ≤ total

namespace CenterRanks
variable (Z : CenterRanks) {G : Type g} [Group G] {K : Subgroup G} (D : IndexTwo K)

/-- The correction from the signed terminal object to the assigned extension. -/
def correction : G →* ℂˣ := D.character ^ (Z.total - Z.fixed)

theorem trivial_on : K ≤ (Z.correction D).ker := by
  intro x hx
  change Z.correction D x = 1
  rw [correction, MonoidHom.pow_apply, D.character_of_mem hx, one_pow]

theorem outside : (Z.correction D D.ε : ℂ) = (-1 : ℂ) ^ (Z.total - Z.fixed) := by
  rw [correction, MonoidHom.pow_apply, D.character_of_not_mem D.not_mem]
  simp

theorem degree (m : ℕ) :
    (-1 : ℂ) ^ (m + Z.total) = (Z.correction D D.ε : ℂ) * ((-1 : ℂ) ^ Z.fixed * (-1 : ℂ) ^ m) := by
  rw [outside, ← mul_assoc, ← pow_add, Nat.sub_add_cancel Z.le, ← pow_add, Nat.add_comm]

variable {ι : Type i} [LinearOrder ι] (a : Equiv.Perm ι) (p : Finset ι)

/-- Removing roots adds a split direction per root, and a fixed direction
per orbit for a stable cut. -/
def levi : CenterRanks where
  total := Z.total + p.card
  fixed := Z.fixed + orbitCount a p
  le := Nat.add_le_add Z.le (Finset.card_filter_le _ _)

/-- The orientation converts the Levi discrepancy into the ambient one. -/
theorem transfer (ha : Function.Involutive a) (hp : p.map a.toEmbedding = p)
    {G' : Type g'} [Group G'] {K' : Subgroup G'} (D' : IndexTwo K') :
    orientationSign a p * ((Z.levi a p).correction D' D'.ε : ℂ) = (Z.correction D D.ε : ℂ) := by
  have h : orbitCount a p ≤ p.card := Finset.card_filter_le _ _
  have z := Z.le
  rw [outside, outside]
  apply mul_left_cancel₀ (pow_ne_zero p.card (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [← mul_assoc, neg_one_pow_card_mul_orientationSign a ha p hp, ← pow_add, ← pow_add]
  congr 1
  simp only [levi]
  omega

theorem fixed_cut (h : ∀ i ∈ p, a i = i) :
    (Z.levi a p).total - (Z.levi a p).fixed = Z.total - Z.fixed := by
  have he : p.filter (fun i => i ≤ a i) = p :=
    Finset.filter_true_of_mem fun i hi => le_of_eq (h i hi).symm
  simp only [levi, orbitCount, he, Nat.add_sub_add_right]

/-- One exchanged fork, with any number of other fixed removed roots. -/
theorem fork_cut {i j : ι} (hi : i ∈ p) (hj : j ∈ p) (hij : i < j)
    (hai : a i = j) (haj : a j = i) (h : ∀ k ∈ p, k ≠ i → k ≠ j → a k = k) :
    (Z.levi a p).total - (Z.levi a p).fixed = Z.total - Z.fixed + 1 := by
  have he : p.filter (fun k => k ≤ a k) = p.erase j := by
    ext k
    rw [Finset.mem_filter, Finset.mem_erase]
    by_cases hkj : k = j
    · subst k
      simp [haj, not_le.mpr hij]
    by_cases hki : k = i
    · subst k
      simp [hi, hai, hij.le, hij.ne]
    by_cases hk : k ∈ p
    · simp [h k hk hki hkj, hk, hkj]
    simp [hk]
  have hcard := Finset.card_erase_add_one hj
  have hz := Z.le
  simp only [levi, orbitCount, he]
  omega

theorem split_plane : (⟨1, 0, by decide⟩ : CenterRanks).correction D = D.character := by
  exact pow_one D.character

section Traces
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [TotallyDisconnectedSpace G] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure K} [μ.IsHaarMeasure] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type r} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ G V} {ρ : Representation ℂ G W}

/-- Put a comparison obtained by `ComponentEuler.trace_of_expansion` in the
normalization used for the assigned summands. -/
theorem normalize (ha : Function.Involutive a) (hp : p.map a.toEmbedding = p)
    {G' : Type g'} [Group G'] {K' : Subgroup G'} (D' : IndexTwo K')
    (tr : ComponentFamily.TraceAgreement D μ σ ρ
      (orientationSign a p * ((Z.levi a p).correction D' D'.ε : ℂ))) :
    ComponentFamily.TraceAgreement D μ σ ρ (Z.correction D D.ε : ℂ) := by
  rwa [Z.transfer D a p ha hp D'] at tr

end Traces
end CenterRanks

namespace ComponentEuler
variable {L : LocalGroup.{g}}
variable [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (M : L.AubertModels.{g,max g r}) (π : L.Irr.{g,max g r}) (m : ℕ) (Z : CenterRanks)
  (ν : Measure L.identity.toSubgroup) [ν.IsHaarMeasure]
local notation "K" => L.identity.toSubgroup

/-- Stable terms in the outer virtual character, with their absolute
fixed split ranks. The measure on the subgroup is the induced measure. -/
def StableTerms (E : ExactTerminal C (L.model π) m) : Prop :=
  ν = L.haar.comap ((↑) : (K) → L.X) ∧
  ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) →
    M.outer π f = ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map C.action.a.toEmbedding = s),
      (-1 : ℂ) ^ (Z.fixed + orbitCount C.action.a s) *
        term C (L.model π) m ν E s (outerRestriction C.isOpen D f)

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ L.X V}

set_option maxHeartbeats 1600000 in
/-- The raw terminal realization has exactly the outer character prescribed
by the difference of split ranks. -/
theorem outer_of_stable (E : ExactTerminal C (L.model π) m)
    (q : σ.Equiv (C.fullObj m (L.model π)).representation)
    (rank : M.rank π = m + Z.total) (terms : StableTerms C M π m Z ν E) :
    ∃ b : IsAdmissible σ, ComponentAssignment.OuterFormula D M π (Z.correction D) b := by
  obtain ⟨h, ht⟩ := terminal_trace C (L.model π) m ν E q
  let b := isAdmissible_of_comp_subtype C.isOpen σ h
  refine ⟨b, fun f hf => ?_⟩
  rw [rank, Z.degree D m, character_of_vanish_on C.isOpen L.haar ν terms.1 D σ b h f hf,
    mul_assoc, mul_assoc, ← ht, terms.2 f hf, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [pow_add, mul_assoc]

/-- Supply the assigned summand criterion using the geometric stable-term
formula and a connected overlap, even for reducible restriction. -/
theorem summand_of_stable (E : ExactTerminal C (L.model π) m)
    (q : σ.Equiv (C.fullObj m (L.model π)).representation)
    (rank : M.rank π = m + Z.total) (terms : StableTerms C M π m Z ν E)
    (comp : M.Computes π) (i : σ.IsIrreducible)
    (overlap : ∃ P : Representation.IntertwiningMap (σ.comp (K).subtype)
      ((M.sharp π).representation.comp (K).subtype), P ≠ 0) :
    ComponentAssignment.Summand D M π (Z.correction D) σ := by
  obtain ⟨b, h⟩ := outer_of_stable C M π m Z ν E q rank terms
  exact ⟨comp, b, i, overlap, h⟩

end ComponentEuler
end Langlands.Endoscopy.CoTempered
