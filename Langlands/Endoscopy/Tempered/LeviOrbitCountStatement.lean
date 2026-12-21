import Langlands.Endoscopy.Tempered.ConnectedLeviDescentStatement

/-! # Multiplicity of a selected orbit in Levi restriction -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open Classification MeasureTheory

universe g r o j t

namespace ConnectedLevi

/-- Full occurrences whose restriction contains a label in the selected family. -/
abbrev hits {F : Type o} {J : Type j} {I : F → Type t}
    (label : ∀ b, I b → J) (A : Set J) := {b : F // ∃ k, label b k ∈ A}

/-- The full representations meeting the selected labels form one fibre.
In index two they are closed under determinant twist and contain the
specified representative. Its conjugate must also have a selected label. -/
def OrbitFibre {M : Type g} [Group M] [TopologicalSpace M]
    (H : Subgroup M) [MeasurableSpace H] (ν : Measure H)
    {F : Type o} {Z : F → Type r} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    (π : ∀ b, Representation ℂ M (Z b)) {J : Type j} (C : CharacterFamily.{g,j,r} H J)
    {I : F → Type t} (label : ∀ b, I b → J) (A : Set J) (d : J) (n : ℕ) : Prop :=
  let B := hits label A
  let τ := fun b : B => (π b.val).comp H.subtype
  d ∈ A ∧ ((n = 1 ∧ Subsingleton B ∧ ∀ b : B, Nonempty ((C.rep d).Equiv (τ b))) ∨
    (n = 2 ∧ ∃ (ε : M) (c : H ≃ₜ* H),
      ε ∉ H ∧ ε * ε = 1 ∧ (∀ x : M, x ∈ H ∨ ∃ h : H, x = ε * h) ∧
      (∀ h : H, (h : M) * ε = ε * (c h : M)) ∧ MeasurePreserving c ν ν ∧
      (∀ b : B, (π b.val).IsIrreducible) ∧
      (∀ b a : B, Nonempty ((π b.val).Equiv (π a.val)) → b = a) ∧
      (∀ b : B, ∃ j : (C.rep d).IntertwiningMap (τ b), j ≠ 0) ∧
      (∀ b : B, ∃ a : B, ∃ e : Representation.Equiv (τ b) (τ a),
        ∀ x, e (π b.val ε x) = -π a.val ε (e x)) ∧
      ∃ d' ∈ A, Nonempty (Representation.Equiv ((C.rep d).comp c.toMonoidHom) (C.rep d'))))

end ConnectedLevi

/-- Count occurrences across all restrictions, allowing the two connected
labels of a split restriction to be distinct. -/
def LeviOrbitCountStatement : Prop :=
  ∀ {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [TotallyDisconnectedSpace M] (H : Subgroup M) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {F : Type o} [Fintype F] {Z : F → Type r} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    (π : ∀ b, Representation ℂ M (Z b)), (∀ b, IsAdmissible ((π b).comp H.subtype)) →
  ∀ {J : Type j} [Fintype J] (C : CharacterFamily.{g,j,r} H J),
    (Pairwise fun a b => ¬ Nonempty ((C.rep a).Equiv (C.rep b))) →
  ∀ {I : F → Type t} [∀ b, Fintype (I b)] (label : ∀ b, I b → J),
    (∀ b, Nonempty (Summands ((π b).comp H.subtype) (fun k => C.rep (label b k)))) →
    (∀ d, ∃ b k, label b k = d) →
  ∀ (A : Set J) (d : J) (n : ℕ), ConnectedLevi.OrbitFibre H ν π C label A d n →
    (∑ b, ∑ k, if label b k ∈ A then 1 else 0) = n

end Langlands.Endoscopy.Tempered
