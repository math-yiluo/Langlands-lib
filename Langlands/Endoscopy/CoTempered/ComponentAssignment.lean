import Langlands.Endoscopy.CoTempered.ComponentSpecialization
import Langlands.Endoscopy.CoTempered.TerminalImages
import Langlands.Representation.Aubert.Twisted.IndexTwoPieces
import Langlands.Representation.Aubert.Twisted.TerminalTwist
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Character.SeparationProof
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Twist.PullbackProof

/-! # Detecting the assigned extension on a terminal summand -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted HarmonicAnalysis

universe g r z j

namespace ComponentAssignment
variable {L : LocalGroup.{g}} (D : IndexTwo L.identity.toSubgroup)
  {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ L.X V}
  {W : Type z} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ L.X W}

local notation "K" => L.identity.toSubgroup
local notation "Θ" => Character.distribution L.haar

include D in
theorem open_kernel (χ : L.X →* ℂˣ) (hχ : K ≤ χ.ker) : IsOpen (χ.ker : Set L.X) := by
  rcases D.character_eq_or χ hχ with rfl | rfl
  · simp
  · exact D.open_character L.identity.isOpen

private theorem locally_constant (χ : L.X →* ℂˣ) (ho : IsOpen (χ.ker : Set L.X)) :
    IsLocallyConstant fun x => (χ x : ℂ) :=
  (isLocallyConstant_of_isOpen_character_ker χ ho).comp (fun u => (u : ℂ))

/-- A quotient twist scales the character on the outer component by its value at ε. -/
theorem outer_twist (χ : L.X →* ℂˣ) (hχ : K ≤ χ.ker)
    (a : IsAdmissible ρ) (b : IsAdmissible (twist χ ρ))
    (f : SchwartzBruhat L.X) (hf : ∀ x, x ∈ L.identity → f x = 0) :
    Θ (twist χ ρ) b f = (χ D.ε : ℂ) * Θ ρ a f := by
  have hl := locally_constant (L := L) χ (open_kernel D χ hχ)
  rw [Character.distribution_twist_weightedTest _ _ a χ hl]
  have hw : Character.weightedTest χ hl f = (χ D.ε : ℂ) • f := by
    apply Hecke.TestFunction.ext
    intro x
    change (χ x : ℂ) * f x = (χ D.ε : ℂ) * f x
    by_cases hx : x ∈ L.identity
    · rw [hf x hx, mul_zero, mul_zero]
    rcases D.character_eq_or χ hχ with rfl | rfl
    · rfl
    · rw [D.character_of_not_mem hx, D.character_of_not_mem D.not_mem]
  rw [hw, map_smul, smul_eq_mul]

include D in
/-- A nonzero map on the identity component and agreement on all outer tests
detect an equivalence of irreducible full representations. -/
theorem equiv_iff_outer (a : IsAdmissible σ) (b : IsAdmissible ρ)
    (i : σ.IsIrreducible) (j : ρ.IsIrreducible)
    (P : Representation.IntertwiningMap (σ.comp (K).subtype) (ρ.comp (K).subtype)) (hP : P ≠ 0) :
    Nonempty (σ.Equiv ρ) ↔
      ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) → Θ σ a f = Θ ρ b f := by
  constructor
  · rintro ⟨e⟩ f _
    rw [Character.distribution_eq_of_equiv L.haar a b e]
  intro h
  rcases D.equiv_or_equiv_twist σ ρ i j P hP with ok | ne
  · exact ok
  obtain ⟨e⟩ := ne
  have ho := D.open_character L.identity.isOpen
  have hl := locally_constant (L := L) D.character ho
  have c := (isAdmissible_twist_iff D.character ρ ho).mpr b
  have he := Character.distribution_eq_of_equiv L.haar a c e
  apply CharacterSeparation.nonempty_equiv_of_distribution_eq L.haar a b i j
  ext f
  let g := f - Character.weightedTest D.character hl f
  have hg : ∀ x, x ∈ L.identity → g x = 0 := by
    intro x hx
    change f x - (D.character x : ℂ) * f x = 0
    rw [D.character_of_mem hx, Units.val_one, one_mul, sub_self]
  have hneg := outer_twist D D.character (le_of_eq D.character_ker.symm) b c g hg
  rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_mul, ← he,
    h g hg] at hneg
  have hz : Θ ρ b g = 0 := by
    have ht : (2 : ℂ) * Θ ρ b g = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← hneg, sub_self]
    exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
  rw [he, Character.distribution_twist_weightedTest _ _ b _ hl]
  exact (sub_eq_zero.mp ((map_sub (Θ ρ b) _ _).symm.trans hz)).symm

/-- The trace formula for the raw terminal extension, with a possible common
component correction relative to the assigned model. -/
def OuterFormula (M : L.AubertModels.{g,z}) (π : L.Irr.{g,z})
    (χ : L.X →* ℂˣ) (a : IsAdmissible σ) : Prop :=
  ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) →
    (-1 : ℂ) ^ M.rank π * Θ σ a f = (χ D.ε : ℂ) * M.outer π f

/-- Convert a trace computation in degree `d` to the convention of the
assignment. The ratio of the two signs is the outside character value. -/
theorem OuterFormula.of_degree (M : L.AubertModels.{g,z}) (π : L.Irr.{g,z})
    (χ : L.X →* ℂˣ) (a : IsAdmissible σ) (d : ℕ)
    (parity : (-1 : ℂ) ^ M.rank π = (χ D.ε : ℂ) * (-1 : ℂ) ^ d)
    (raw : ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) →
      (-1 : ℂ) ^ d * Θ σ a f = M.outer π f) :
    OuterFormula D M π χ a := by
  intro f hf
  rw [parity, mul_assoc, raw f hf]

/-- In degree zero with assigned rank one, the correction is the nontrivial
character, as for the split orthogonal plane. -/
theorem OuterFormula.rank_one (M : L.AubertModels.{g,z}) (π : L.Irr.{g,z})
    (a : IsAdmissible σ) (rank : M.rank π = 1)
    (raw : ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) →
      Θ σ a f = M.outer π f) :
    OuterFormula D M π D.character a := by
  intro f hf
  rw [rank, pow_one, D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, raw f hf]

/-- The outer trace computation is precisely the remaining condition for
identifying a terminal image up to a prescribed quotient character. -/
theorem assigned_iff (M : L.AubertModels.{g,z}) (π : L.Irr.{g,z}) (hM : M.Computes π)
    (χ : L.X →* ℂˣ) (hχ : K ≤ χ.ker) (a : IsAdmissible σ) (i : σ.IsIrreducible)
    (P : Representation.IntertwiningMap (σ.comp (K).subtype) ((M.sharp π).representation.comp (K).subtype))
    (hP : P ≠ 0) :
    Nonempty (σ.Equiv (twist χ (M.sharp π).representation)) ↔ OuterFormula D M π χ a := by
  have ht : (twist χ (M.sharp π).representation).comp (K).subtype =
      (M.sharp π).representation.comp (K).subtype := by
    have hc : χ.comp (K).subtype = 1 := MonoidHom.ext fun x => hχ x.property
    rw [twist_comp, hc, twist_one]
  have hn : ∃ Q : Representation.IntertwiningMap (σ.comp (K).subtype)
      ((twist χ (M.sharp π).representation).comp (K).subtype), Q ≠ 0 := by
    rw [ht]
    exact ⟨P, hP⟩
  obtain ⟨Q, hQ⟩ := hn
  have b := (isAdmissible_twist_iff χ _ (open_kernel D χ hχ)).mpr (M.admissible π)
  have j := (isIrreducible_twist_iff χ (M.sharp π).representation).mpr (M.irreducible π)
  rw [equiv_iff_outer D a b i j Q hQ]
  unfold OuterFormula
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hf
  rw [outer_twist D χ hχ (M.admissible π) b f hf, (hM f).2 hf, mul_left_comm (χ D.ε : ℂ),
    mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

/-- Data on an irreducible terminal image. The map on the identity component
need not be bijective, and its source restriction may be reducible. -/
structure Summand (M : L.AubertModels.{g,z}) (π : L.Irr.{g,z})
    (χ : L.X →* ℂˣ) (σ : Representation ℂ L.X V) : Prop where
  computes : M.Computes π
  admissible : IsAdmissible σ
  irreducible : σ.IsIrreducible
  overlap : ∃ P : Representation.IntertwiningMap (σ.comp (K).subtype)
    ((M.sharp π).representation.comp (K).subtype), P ≠ 0
  outer : OuterFormula D M π χ admissible

theorem Summand.assigned {D : IndexTwo (K)} {M : L.AubertModels.{g,z}} {π : L.Irr.{g,z}}
    {χ : L.X →* ℂˣ} (s : Summand D M π χ σ) (hχ : K ≤ χ.ker) :
    Nonempty (σ.Equiv (twist χ (M.sharp π).representation)) := by
  obtain ⟨P, hP⟩ := s.overlap
  exact (assigned_iff D M π s.computes χ hχ s.admissible s.irreducible P hP).mpr s.outer

end ComponentAssignment

namespace AubertModel.TerminalComparison
universe h s
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}
    {M : AubertModel.{g,r,h} ρ A σ R} {hs : IsSmooth σ}
    {F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G}
    {C : M.TerminalComparison hs F} {H : Subgroup G} {D : IndexTwo H}

local notation "X" => F.obj (SmoothRep.of σ hs)

/-- A single nonzero value identifies the sign on the entire special fibre.
The same comparison map is used for both signs. -/
theorem outside_of_regular_test (S : C.Specialization D) (range : H ≤ M.restrict.range)
    (χ : G →* ℂˣ) (x : X) (hx : C.comparison x ≠ 0)
    (test : C.comparison ((X).representation D.ε x) =
      (χ D.ε : ℂ) • ρ D.ε (C.comparison x)) (y : X) :
    C.comparison ((X).representation D.ε y) = (χ D.ε : ℂ) • ρ D.ε (C.comparison y) := by
  obtain ⟨η, _, e, he⟩ := signed_of_regular S range
  have h (t : X) : C.comparison ((X).representation D.ε t) =
      (η D.ε : ℂ) • ρ D.ε (C.comparison t) := by
    rw [← he, ← he]
    exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap D.ε t
  have hne : ρ D.ε (C.comparison x) ≠ 0 := by
    intro hz
    exact hx (by simpa only [D.epsilon_epsilon, map_zero] using congrArg (ρ D.ε) hz)
  have hsign := smul_left_injective ℂ hne ((h x).symm.trans test)
  rw [h y, hsign]

end AubertModel.TerminalComparison

namespace DualImages
universe h
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {J : Type j} [Fintype J] {U : J → Type z} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)
    {L : LocalGroup.{g}} (D : IndexTwo L.identity.toSubgroup) (M : L.AubertModels.{g,z})
    (e : L.X ≃ₜ* G) (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X)
    [F.Additive] (hs : IsSmooth σ)
    {W : Type r} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ L.X W)
    (a c : J → L.Irr.{g,z}) (A : J → SmoothRep.{0,g,r} ℂ L.X)

set_option maxHeartbeats 1200000 in
/-- Transport a splitting using the sign on one vector of the total comparison
and the signed outer trace of each terminal image. -/
def ofComponentAssignment
    (src : ∀ b, Representation.Equiv ((τ b).comp e.toMonoidHom) (A b).representation)
    (label : ∀ b, M.dual (a b) = c b)
    (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    (parts : ∀ b, ComponentAssignment.Summand D M (a b) χ (F.obj (A b)).representation)
    {B : ρ.IntertwiningMap ρ}
    {R : Representation.IntertwiningMap (σ.comp e.toMonoidHom) (σ.comp e.toMonoidHom)}
    {O : AubertModel.{g,r,h} ρ B (σ.comp e.toMonoidHom) R}
    (C : O.TerminalComparison (isSmooth_comp e.toMonoidHom e.continuous hs) F)
    (T : C.Specialization D) (range : L.identity.toSubgroup ≤ O.restrict.range)
    (x : F.obj (SmoothRep.pullback e (SmoothRep.of σ hs))) (hx : C.comparison x ≠ 0)
    (test : C.comparison ((F.obj (SmoothRep.pullback e (SmoothRep.of σ hs))).representation
      D.ε x) = (χ D.ε : ℂ) • ρ D.ε (C.comparison x)) :
    DualImages S ρ (fun b => (L.model (c b)).representation) :=
  ofCommonCharacter S M e F hs ρ a c A src label χ (ComponentAssignment.open_kernel D χ hχ)
    (fun b => Classical.choice ((parts b).assigned hχ))
    (C.signedEquiv D range χ (fun k => hχ k.property)
      (AubertModel.TerminalComparison.outside_of_regular_test T range χ x hx test))

end DualImages
end Langlands.Endoscopy.CoTempered
