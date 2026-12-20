import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement

/-! # The paired Levi operator on connected inducing classes -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification
open scoped Classical

universe g r o j

namespace ConnectedLevi
variable {M : Type g} [Group M] [TopologicalSpace M]
    (L : OpenSubgroup M) {F : Type o} {Z : F → Type r}
    [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    (π : ∀ b, Representation ℂ M (Z b)) {J : Type j}
    (C : CharacterFamily.{g,j,r} L J) (w : M ≃* M) (W : L ≃* L)
    (A : ∀ b, Representation.Equiv ((π b).comp w.symm.toMonoidHom) (π b))

abbrev res (b : F) := (π b).comp L.toSubgroup.subtype

/-- Identify the connected packet by occurrence as an irreducible subrepresentation. -/
structure PacketRestriction : Prop where
  admissible : ∀ b, IsAdmissible (π b)
  irreducible : ∀ b, (π b).IsIrreducible
  distinct : Pairwise fun a d => ¬ Nonempty ((C.rep a).Equiv (C.rep d))
  contains : ∀ {V : Type r} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L V),
    ρ.IsIrreducible → ∀ b, (∃ f : ρ.IntertwiningMap (res L π b), Function.Injective f) →
      ∃ d, Nonempty (ρ.Equiv (C.rep d))
  realized : ∀ d, ∃ b, ∃ f : (C.rep d).IntertwiningMap (res L π b), f ≠ 0

/-- Full representation comparisons on the part with a fixed connected constituent.
In the index-two case the second comparison uses the determinant twist. -/
structure PairedTwists : Prop where
  restricts : ∀ h : L, (W.symm h : M) = w.symm (h : M)
  compatible : ∀ (d : FixedClass C W) b,
    (∃ f : (C.rep d.val).IntertwiningMap (res L π b), Function.Injective f) →
    ∀ c (χ : M →* ℂˣ), (∀ x ∈ L, χ x = 1) →
    ∀ e : (π b).Equiv (twist χ (π c)), ∀ v, e (A b v) = A c (e v)

/-- A list with repetitions in each restriction and one paired operator per
fixed class, compatible with all its appearances. -/
structure Branches where
  I : F → Type
  [fin : ∀ b, Fintype (I b)]
  label : ∀ b, I b → J
  pieces : ∀ b, Summands (res L π b) (fun k => C.rep (label b k))
  onto : ∀ d, ∃ b k, label b k = d
  B : ∀ d : FixedClass C W,
    Representation.Equiv ((C.rep d.val).comp W.symm.toMonoidHom) (C.rep d.val)
  fixed : ∀ (d : FixedClass C W) b (f : (C.rep d.val).IntertwiningMap (res L π b)) x,
    A b (f x) = f (B d x)
  exchanged : ∀ b k,
    ¬ Nonempty (Representation.Equiv ((C.rep (label b k)).comp W.symm.toMonoidHom)
      (C.rep (label b k))) → ∀ x, (pieces b).proj k (A b ((pieces b).inc k x)) = 0

attribute [instance] Branches.fin
end ConnectedLevi

open ConnectedLevi

/-- Descent through an open normal Levi of index one or two, including
classes moved by the Weyl element. -/
def ConnectedLeviDescentStatement : Prop :=
  ∀ {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (L : OpenSubgroup M) [L.toSubgroup.Normal] [L.toSubgroup.FiniteIndex],
    ((∀ x : M, x ∈ L) ∨ ∃ (χ : M →* ℂˣ) (ε : M), ε ∉ L ∧ ε ^ 2 = 1 ∧
      ∀ x, (χ x : ℂ) = if x ∈ L then 1 else -1) →
    ∀ {F : Type o} {Z : F → Type r} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
      (π : ∀ b, Representation ℂ M (Z b)) {J : Type j} (C : CharacterFamily.{g,j,r} L J)
      (w : M ≃* M) (W : L ≃* L)
      (A : ∀ b, Representation.Equiv ((π b).comp w.symm.toMonoidHom) (π b)),
      PacketRestriction L π C → PairedTwists L π C w W A → Nonempty (Branches L π C w W A)

end Langlands.Endoscopy.Tempered
