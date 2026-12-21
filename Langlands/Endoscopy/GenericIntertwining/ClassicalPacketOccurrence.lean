import Langlands.Endoscopy.Classification.LocalSystem

/-! # Occurrences in the tempered packets of a local packet system

For a local packet table `B` (module `Langlands.Endoscopy.Classification.LocalPackets`), a
key `x` and a continuous isomorphism `e` from the group of points `(B.group x).X` onto a
concrete topological group `H` (for instance a classical matrix model), these predicates say
that a representation `σ` of `H` is a member of the packet of `x`, that a tempered parameter
class is represented by a given L-parameter, and that the tempered part of Arthur's
Theorem 1.5.1 holds for a local system in all degrees below `N`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter

universe u v w i g r o a y z

/-- Through the continuous isomorphism `e : (B.group x).X ≃ₜ* H`, the representation `σ` of
`H` is isomorphic to the model of the label of some occurrence of the packet of `x`. -/
def RepresentsOccurrence {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    {H : Type y} [Group H] [TopologicalSpace H] (e : (B.group x).X ≃ₜ* H)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V) : Prop :=
  ∃ j : (B.packet x).Occ, Nonempty (Representation.Equiv (σ.comp e.toMulEquiv.toMonoidHom)
    ((B.group x).model ((B.packet x).label j)).representation)

/-- Through the continuous isomorphism `e` from the identity subgroup of `(B.group x).X` onto
`H`, the representation `σ` of `H` maps nonzero and equivariantly into the restriction to the
identity subgroup of the model of the label of some occurrence of the packet of `x`. For an
even orthogonal key, whose group of points is the full orthogonal group, this says that the
irreducible `σ` of the special orthogonal group lies in the restriction of a packet member. -/
def RepresentsIdentityOccurrence {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    {H : Type y} [Group H] [TopologicalSpace H]
    (e : (B.group x).identity.toSubgroup ≃ₜ* H)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V) : Prop :=
  ∃ (j : (B.packet x).Occ) (f : Representation.IntertwiningMap
      (σ.comp e.toMulEquiv.toMonoidHom)
      ((((B.group x).model ((B.packet x).label j)).representation).comp
        (B.group x).identity.toSubgroup.subtype)), f ≠ 0

/-- The tempered parameter class `c` of `G` is the class of a tempered representative whose
restriction to Arthur coordinate one is the L-parameter `φ`. -/
def RepresentsTemperedParameter {W : Type u} [Group W] [TopologicalSpace W]
    (G : Index (Quadratic W)) (c : G.Param) (φ : LRep .nonarchimedean G.Weil G.degree) :
    Prop :=
  ∃ ψ : ARep .nonarchimedean G.Weil G.degree,
    aClassOf ψ = c.val ∧ TemperedA ψ ∧ restrictHom ψ.val = φ.val

/-- The tempered input of Arthur's Theorem 1.5.1 for the local system `L` in all degrees below
`N`: for every index `H` of degree `< N` and every tempered parameter `φ` of `H`, the
character relations `L.Character H φ` hold and the packet of `φ` is a tempered subset with a
character labeling (`PacketTable.TemperedSubset`). -/
def TemperedPacketsBelow {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (N : ℕ) : Prop :=
  ∀ H : Index (Quadratic W), H.degree < N → ∀ φ : H.Param, H.Tempered φ →
    L.Character H φ ∧ (L.table H.extension).TemperedSubset (H.key φ)

end Langlands.Endoscopy.GenericIntertwining
