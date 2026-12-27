import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Representation.Hecke.ActionProjection
import Langlands.Representation.Character.SeparationProof
import Mathlib.RepresentationTheory.Character

/-! Detection of a commuting finite group on a family of smooth representations. -/

noncomputable section

namespace Langlands.Endoscopy.Classification.CompactDetection

open MeasureTheory HarmonicAnalysis Module

universe u v w i

variable {H : Type u} [Group H] {J : Type i} [Fintype J]

/-- Equality of the total character with its value at one forces every action
in the family to be trivial. Multiplicities are allowed. -/
theorem trivial_of_sum_trace [Fintype H] {V : J → Type v}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]
    (τ : ∀ j, Representation ℂ H (V j))
    (ht : ∀ h : H, ∑ j, (τ j).character h = ∑ j, (τ j).character 1)
    (j : J) (h : H) : τ j h = 1 := by
  have hcard : (Nat.card H : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  let := invertibleOfNonzero hcard
  have havg : ∑ j, (finrank ℂ (τ j).invariants : ℂ) = ∑ j, (finrank ℂ (V j) : ℂ) := by
    simp_rw [← Representation.card_inv_mul_sum_char_eq_finrank]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [ht, Representation.char_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      inv_mul_cancel_left₀ hcard]
  have heq : ∑ j, finrank ℂ (τ j).invariants = ∑ j, finrank ℂ (V j) := by
    exact_mod_cast havg
  have hj := (Finset.sum_eq_sum_iff_of_le
    (fun k (_ : k ∈ (Finset.univ : Finset J)) => (τ k).invariants.finrank_le)).mp heq j
    (Finset.mem_univ j)
  have htop := Submodule.eq_top_of_finrank_eq hj
  ext x
  have hx : x ∈ (τ j).invariants := htop.symm ▸ Submodule.mem_top
  exact hx h

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Restriction

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (τ : Representation ℂ H V)
    (hc : ∀ h g v, ρ g (τ h v) = τ h (ρ g v))

/-- The commuting action restricted to the fixed space of a subgroup. -/
def fixedAction (hc : ∀ h g v, ρ g (τ h v) = τ h (ρ g v)) (K : Subgroup G) : Representation ℂ H (fixedVectors ρ K) where
  toFun h := (τ h).restrict (p := fixedVectors ρ K) (by
    intro x hx k
    change ρ (k : G) (τ h x) = τ h x
    rw [hc, show ρ (k : G) x = x from hx k])
  map_one' := by
    ext v
    change τ 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' h k := by
    ext v
    change τ (h * k) v.val = τ h (τ k v.val)
    rw [map_mul]
    rfl

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Testing a twist on a normalized indicator computes its fixed-space character. -/
theorem trace_indicator (hρ : IsAdmissible ρ) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (h : H) :
    BaseChange.twistedDistribution μ ρ hρ (τ h)
        (Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) =
      (fixedAction ρ τ hc K.toSubgroup).character h := by
  let := hρ.2 K
  let f := Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
  have hrange : ((Hecke.integratedAction μ ρ hρ.1 f).comp (τ h)).range ≤
      fixedVectors ρ K.toSubgroup := by
    rintro _ ⟨x, rfl⟩
    exact Hecke.heckeAction_normalizedIndicator_mem μ ρ hρ.1 K hK (τ h x)
  rw [BaseChange.twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ _ hrange,
    Representation.character]
  congr 1
  ext v
  exact Hecke.heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK
    ((fixedAction ρ τ hc K.toSubgroup h v).property)

end Restriction

/-- It suffices to compare the sums on normalized indicators inside any prescribed
open subgroup. No irreducibility or inequivalence assumption is needed. -/
theorem trivial_of_indicators [Finite H] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (U : OpenSubgroup G)
    {V : J → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ G (V j)) (hρ : ∀ j, IsAdmissible (ρ j))
    (τ : ∀ j, Representation ℂ H (V j)) (hc : ∀ j h g v, ρ j g (τ j h v) = τ j h (ρ j g v))
    (ht : ∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)), K ≤ U → ∀ h : H,
      let f := Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
      ∑ j, BaseChange.twistedDistribution μ (ρ j) (hρ j) (τ j h) f =
        ∑ j, BaseChange.twistedDistribution μ (ρ j) (hρ j) (τ j 1) f)
    (j : J) (h : H) : τ j h = 1 := by
  let := Fintype.ofFinite H
  ext v
  obtain ⟨U', hU'⟩ := (hρ j).1 v
  obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ (U ⊓ U')
  have hv : v ∈ fixedVectors (ρ j) K.toSubgroup := fun k => hU' ⟨k, (hKU k.property).2⟩
  let : ∀ j, FiniteDimensional ℂ (fixedVectors (ρ j) K.toSubgroup) := fun j => (hρ j).2 K
  let σ := fun j => fixedAction (ρ j) (τ j) (hc j) K.toSubgroup
  have heq : ∀ a : H, ∑ k, (σ k).character a = ∑ k, (σ k).character 1 := by
    intro a
    simp_rw [σ, ← fun k => trace_indicator (ρ k) (τ k) (hc k) μ (hρ k) K hK]
    exact ht K hK (hKU.trans inf_le_left) a
  exact congrArg Subtype.val (LinearMap.congr_fun (trivial_of_sum_trace σ heq j h) ⟨v, hv⟩)

end Langlands.Endoscopy.Classification.CompactDetection
