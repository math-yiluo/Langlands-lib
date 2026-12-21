import Langlands.Endoscopy.CoTempered.TerminalComparison
import Langlands.Endoscopy.CoTempered.RegularSpecializationProof

/-! # Comparing the two outside actions by regular specialization -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Aubert.Twisted Filter _root_.Topology

universe g r s h
section Families
variable {G : Type g} [Group G] {K : Subgroup G} (D : IndexTwo K)
    {U : Type s} [AddCommGroup U] [Module ℂ U]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    (τ : ℂ → Representation ℂ G U) (ρ : ℂ → Representation ℂ G V)

/-- A regular deformation of a connected comparison, with regular conjugate
by the two actions of the outside involution. -/
structure ComponentFamily (c : U →ₗ[ℂ] V) where
  comparison : RegularFamily (fun z => (τ z).comp K.subtype) (fun z => (ρ z).comp K.subtype)
  value : comparison.op 0 = c
  conjugate_regular : ∀ x (φ : Module.Dual ℂ V),
    Tendsto (fun z => φ (ρ z D.ε (comparison.op z (τ z D.ε x)))) (𝓝 0)
      (𝓝 (φ (ρ 0 D.ε (c (τ 0 D.ε x)))))
  generic : GenericallyIrreducible (fun z => (τ z).comp K.subtype) (fun z => (ρ z).comp K.subtype)
  countable : Module.rank ℂ U ≤ Cardinal.aleph0

namespace ComponentFamily
variable {D τ ρ} {c : U →ₗ[ℂ] V} (C : ComponentFamily D τ ρ c)

/-- For fixed outside operators in the common model only the regularity of the
original comparison is needed. -/
def ofFixed (D : IndexTwo K) (τ : ℂ → Representation ℂ G U) (ρ : ℂ → Representation ℂ G V)
    (A : RegularFamily (fun z => (τ z).comp K.subtype) (fun z => (ρ z).comp K.subtype))
    (hc : A.op 0 = c) (source : ∀ᶠ z in 𝓝 0, τ z D.ε = τ 0 D.ε)
    (target : ∀ᶠ z in 𝓝 0, ρ z D.ε = ρ 0 D.ε)
    (generic : GenericallyIrreducible (fun z => (τ z).comp K.subtype)
      (fun z => (ρ z).comp K.subtype)) (countable : Module.rank ℂ U ≤ Cardinal.aleph0) :
    ComponentFamily D τ ρ c where
  comparison := A
  value := hc
  generic := generic
  countable := countable
  conjugate_regular x φ := by
    have t := A.regular (τ 0 D.ε x) (φ.comp (ρ 0 D.ε))
    rw [hc] at t
    refine t.congr' ?_
    filter_upwards [source, target] with z hz hz'
    simp only [hz, hz', LinearMap.comp_apply]

/-- Conjugation by the outside involutions preserves connected intertwining. -/
def conjugate : RegularFamily (fun z => (τ z).comp K.subtype) (fun z => (ρ z).comp K.subtype) where
  op z := ρ z D.ε ∘ₗ C.comparison.op z ∘ₗ τ z D.ε
  intertwines := by
    filter_upwards [C.comparison.intertwines] with z hz
    intro k x
    change ρ z D.ε (C.comparison.op z (τ z D.ε (τ z k x))) =
      ρ z k (ρ z D.ε (C.comparison.op z (τ z D.ε x)))
    rw [D.restrict_epsilon]
    have h : C.comparison.op z (τ z (D.conjugation k) (τ z D.ε x)) =
        ρ z (D.conjugation k) (C.comparison.op z (τ z D.ε x)) := hz (D.conjugation k) (τ z D.ε x)
    rw [h, D.restrict_epsilon, D.conjugation_conjugation]
  regular x φ := by
    simp only [LinearMap.comp_apply, C.value]
    exact C.conjugate_regular x φ

include C in
/-- The sign is forced by involutivity even at a reducible special fibre. -/
theorem outside :
    (∀ x, c (τ 0 D.ε x) = ρ 0 D.ε (c x)) ∨
    (∀ x, c (τ 0 D.ε x) = -(ρ 0 D.ε (c x))) := by
  by_cases hc : c = 0
  · left; simp [hc]
  have hne : C.comparison.op 0 ≠ 0 := by rw [C.value]; exact hc
  obtain ⟨d, hd⟩ := regularSpecialization _ _ C.conjugate C.comparison C.countable C.generic hne
  have h : ∀ x, c (τ 0 D.ε x) = d • ρ 0 D.ε (c x) := by
    intro x
    have hx := LinearMap.congr_fun hd x
    change ρ 0 D.ε (C.comparison.op 0 (τ 0 D.ε x)) = d • C.comparison.op 0 x at hx
    rw [C.value] at hx
    have h' := congrArg (ρ 0 D.ε) hx
    rwa [D.epsilon_epsilon, map_smul] at h'
  have hsq : d ^ 2 = 1 := by
    by_contra hn
    apply hc
    ext x
    have hx := h (τ 0 D.ε x)
    rw [D.epsilon_epsilon, h, map_smul, D.epsilon_epsilon, smul_smul, ← pow_two] at hx
    have hz : (d ^ 2 - 1) • c x = 0 := by rw [sub_smul, one_smul, ← hx, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; simpa only [h1, one_smul] using h
  · right; simpa only [h1, neg_one_smul] using h

include C in
/-- A single nonzero test determines which of the two extensions occurs. -/
theorem outside_of_test (x : U) (hx : c x ≠ 0)
    (he : c (τ 0 D.ε x) = ρ 0 D.ε (c x)) (y : U) :
    c (τ 0 D.ε y) = ρ 0 D.ε (c y) := by
  rcases C.outside with h | h
  · exact h y
  · have e := (he.symm.trans (h x))
    have hz : ρ 0 D.ε (c x) = 0 := by
      have heq : (2 : ℂ) • ρ 0 D.ε (c x) = 0 := by rw [two_smul, ← sub_neg_eq_add, ← e, sub_self]
      exact (smul_eq_zero.mp heq).resolve_left two_ne_zero
    exact (hx (by simpa only [D.epsilon_epsilon, map_zero] using congrArg (ρ 0 D.ε) hz)).elim

end ComponentFamily
end Families

namespace AubertModel.TerminalComparison
open _root_.CategoryTheory
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}
    {M : AubertModel.{g,r,h} ρ A σ R} {hs : IsSmooth σ}
    {F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G}
    (L : M.TerminalComparison hs F) {K : Subgroup G} (D : IndexTwo K)

local notation "X" => F.obj (SmoothRep.of σ hs)

/-- The deformation is taken through the precise isomorphism of the operator model. -/
structure Specialization where
  source : ℂ → Representation ℂ G X
  target : ℂ → Representation ℂ G V
  source_zero : source 0 = (X).representation
  target_zero : target 0 = ρ
  family : ComponentFamily D source target L.comparison.toLinearEquiv.toLinearMap

variable {L D} (S : L.Specialization D)
include S

/-- Either the comparison already intertwines the full actions, or its target
requires exactly the nontrivial quotient character. -/
theorem signed_of_regular (range : K ≤ M.restrict.range) :
    ∃ χ : G →* ℂˣ, (χ = 1 ∨ χ = D.character) ∧
      ∃ e : (X).representation.Equiv (twist χ ρ), ∀ x, e x = L.comparison x := by
  have h := S.family.outside
  rw [S.source_zero, S.target_zero] at h
  rcases h with h | h
  · refine ⟨1, Or.inl rfl, L.signedEquiv D range 1 (fun _ => rfl) ?_, fun _ => rfl⟩
    intro x
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact h x
  · refine ⟨D.character, Or.inr rfl, L.signedEquiv D range D.character
      (fun k => D.character_of_mem k.property) ?_, fun _ => rfl⟩
    intro x
    rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_smul]
    exact h x

/-- The sign cancels on every endomorphism of the induction. -/
theorem fullEndomorphisms_of_regular (stable : M.Q.IsStableUnderRetracts)
    (range : K ≤ M.restrict.range) : M.FullEndomorphisms := by
  obtain ⟨χ, _, e, he⟩ := signed_of_regular S range
  exact L.fullEndomorphisms stable χ e he

end AubertModel.TerminalComparison
end Langlands.Endoscopy.CoTempered
