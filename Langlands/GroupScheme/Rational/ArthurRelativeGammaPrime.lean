import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics

/-! # Arthur's function `Γ'` for standard parabolic subgroups

Arthur, *The trace formula in invariant form* (1981), §2, p.13, formula (2.1). For standard
parabolic subgroups `R ⊆ P` and `H, X ∈ 𝔞_0`,

`Γ'^P_R(H, X) = ∑_{R ⊆ S ⊆ P} (−1)^{dim 𝔞_S^P} τ_R^S(H) τ̂_S^P(H − X)`.

Arthur writes the case `P = G`; the relative form replaces `G` by `P`. The characteristic
functions are `ArthurRelative.tau` and `ArthurRelative.tauHat`. Standard parabolic subgroups are
those containing the minimal parabolic subgroup `P_0` of a generic cocharacter `ν`, recorded by
their sets of simple roots in `Δ_0 = simpleRelativeRoots i ν`.

* `ArthurRelative.gammaPrime`: the function `Γ'^P_R(H, X)`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (ν : cocharacterLattice T) (D : RelativeRootReflectionData i)

/-- **Arthur's `Γ'^P_R(H, X)`** (Arthur 1981, §2, p.13, formula (2.1)), for the standard
parabolic subgroups `R ⊆ P` with `Δ_0^R = SR` and `Δ_0^P = SP`:
`Γ'^P_R(H, X) = ∑_{R ⊆ S ⊆ P} (−1)^{dim 𝔞_S^P} τ_R^S(H) τ̂_S^P(H − X)`, the sum running over the
sets `SS` with `SR ⊆ SS ⊆ SP` and `dim 𝔞_S^P = |SP ∖ SS|`. This reading requires `ν` generic
(`IsGenericCocharacter i ν`, which fixes `P_0`) and `SR ⊆ SP ⊆ simpleRelativeRoots i ν`; the
formula itself is defined for all `ν`, `SR` and `SP`. -/
def gammaPrime (SR SP : Finset (characterLattice T)) (H X : V T) : ℤ :=
  ∑ SS ∈ SP.powerset.filter (SR ⊆ ·),
    (-1) ^ (SP.card - SS.card) * tau hG hi ν D (SR : Set (characterLattice T))
      (SS : Set (characterLattice T)) H *
      tauHat hG hi ν D (SS : Set (characterLattice T)) (SP : Set (characterLattice T)) (H - X)

end Langlands.GroupScheme.ArthurRelative
