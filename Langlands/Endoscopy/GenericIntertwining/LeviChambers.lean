import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # The parabolic subgroups with a given Levi component and their chamber distance

For a group whose parabolic subgroups are the conjugates of a family `std` of
standard parabolic decompositions, `P(M)` is the set of decompositions `M ⋉ N`
conjugate to a standard one with Levi factor carried onto `M`. The Levi subgroups
containing `M` that are minimal among those different from `M` correspond to the
root hyperplanes in `a_M`; two parabolics in `P(M)` lie on opposite sides of such a
hyperplane exactly when their intersections with the corresponding Levi subgroup
differ, and the chamber distance counts these hyperplanes. The file also defines the
extension of a same-Levi family by zero off a set of parabolics.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v w

section Chambers

variable {G : Type u} [Group G] [TopologicalSpace G] {ι : Type w}

/-- The set `P(M)` of parabolic decompositions with Levi factor `M`: the `Q = M ⋉ N_Q`
for which some `g` conjugates a standard decomposition `std i = M_i ⋉ N_i` onto it,
`g M_i g⁻¹ = M`, `g P_i g⁻¹ = Q.P` and `g N_i g⁻¹ = Q.N`. -/
def parabolicsWithLevi (std : ι → Parabolic G) (M : Subgroup G) : Set (LeviParabolic M) :=
  {Q | ∃ (i : ι) (g : G), conjugateSubgroup g (std i).M = M ∧
    conjugateSubgroup g (std i).P = Q.P ∧ conjugateSubgroup g (std i).N = Q.N}

/-- The Levi subgroups containing `M`: the conjugates of standard Levi factors that
contain `M`. -/
def levisContaining (std : ι → Parabolic G) (M : Subgroup G) : Set (Subgroup G) :=
  {L | M ≤ L ∧ ∃ (i : ι) (g : G), conjugateSubgroup g (std i).M = L}

/-- `L` is a Levi subgroup containing `M`, different from `M`, and minimal with these
properties: the Levi subgroup `M_α` attached to a root hyperplane `ker α` of `a_M`. -/
def IsRootLevi (std : ι → Parabolic G) (M L : Subgroup G) : Prop :=
  L ∈ levisContaining std M ∧ L ≠ M ∧
    ∀ L' ∈ levisContaining std M, L' ≤ L → L' = M ∨ L' = L

/-- The chamber distance between `Q, Q'` in `P(M)`: the number of root Levi subgroups
`L ⊇ M` with `Q.P ∩ L ≠ Q'.P ∩ L`, that is, of root hyperplanes of `a_M` separating
the chambers of `Q` and `Q'`. -/
def chamberDistance (std : ι → Parabolic G) (M : Subgroup G) (Q Q' : LeviParabolic M) : ℕ :=
  Set.ncard {L : Subgroup G | IsRootLevi std M L ∧ Q.P ⊓ L ≠ Q'.P ⊓ L}

/-- For every Levi subgroup `M = g M_i g⁻¹` of the group, `chamberDistance std M`
is a chamber distance on `P(M)` in the sense of `ChamberDistance`. -/
def ChamberGeometry (std : ι → Parabolic G) : Prop :=
  ∀ (i : ι) (g : G),
    ChamberDistance (parabolicsWithLevi std (conjugateSubgroup g (std i).M))
      (chamberDistance std (conjugateSubgroup g (std i).M))

end Chambers

section Extension

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

open Classical in
/-- The family equal to `R_{Q'|Q}` for `Q, Q'` in `S` and to `0` otherwise. -/
def SameLeviFamily.extendByZero {M : Subgroup G} {π : Representation ℂ M V}
    (S : Set (LeviParabolic M)) (R : SameLeviFamily M π) : SameLeviFamily M π :=
  fun Q Q' => if Q ∈ S ∧ Q' ∈ S then R Q Q' else 0

end Extension

end Langlands.Endoscopy.GenericIntertwining
