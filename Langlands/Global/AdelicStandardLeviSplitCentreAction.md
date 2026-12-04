# The split centre of a standard Levi subgroup acting on truncated forms

Module `Langlands.Global.AdelicStandardLeviSplitCentreAction`, namespace
`Langlands.Global.ArthurTruncation`.

## Purpose

Let `Q` be the standard parabolic subgroup with `Δ_0^Q = SQ`, `M_Q` its Levi component and
`A_Q` the positive points of the split centre of `M_Q(𝔸)`
(`RestrictionSplitCentre.canonicalSubgroup`). Lapid (*On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, 2011, §5.2, p.320, and §7, p.324) considers
automorphic forms on which `A_Q` acts by a character. This module records two facts about the
action of `A_Q` by left translation: the height `H_0` of Arthur's truncation is additive, and
the relative truncations `Λ^{T,R}`, `R ⊆ Q`, preserve the eigenfunctions.

Both facts are proved first for the Levi and parabolic subgroups of the canonical standard
parabolic family (`StandardParabolicFamily.ofMaximalSplitTorus`), and then for the standard
Levi and parabolic subgroups `Standard.leviScheme i ν J`, `Standard.parabolicScheme i ν J` of a
set `J` of characters equal to the index set `SQ ∩ Δ_0` of `Q` in that family. The second form
applies to `J = SQ`, in which the Levi integrals are written in the Library.

## In the canonical family

* `exists_positivePointMap_eq_of_mem_canonicalSubgroup`: a point of `A_Q` is a positive point
  of the split component of the family, because the image of the positive points of any split
  component of `M_Q` is `A_Q` (`RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup`).
* `exists_height_canonical_mul_family`: for `a ∈ A_Q` there is `v ∈ 𝔞_Q` with
  `H_0(a g) = v + H_0(g)` for all `g ∈ G(𝔸)`. Proof: `a` is the image of a point `t` of the
  maximal split torus whose logarithm is the functional of a real cocharacter `v ∈ 𝔞_Q`
  (`StandardParabolicFamily.exists_torus_of_positivePointMap`), and
  `H_0(t g) = H_0(t) + H_0(g)`, `H_0(t) = v` (`height_torus_mul`, `height_torus_eq`).
* `relativeTruncation_canonical_mul_family`: let `φ` be a continuous function on
  `U_Q(𝔸) M_Q(F) \ G(𝔸)` and `a ∈ A_Q` with `φ(a g) = c φ(g)` for all `g`; then
  `Λ^{T,R} φ(a y) = c Λ^{T,R} φ(y)` for `R ⊆ Q`. This is
  `relativeTruncation_splitComponent_mul_of_eigen` (module
  `Langlands.Global.AdelicRelativeTruncationSplitEquivariance`) for the point of the positive
  split component of the family that corresponds to `a`.

## For the standard Levi subgroup of a set of characters

* `exists_height_canonical_mul` and `relativeTruncation_canonical_mul` are the same two
  statements for `Standard.leviScheme i ν J` with `J` equal to the index set of `Q`. The proofs
  replace `J` by that index set and rewrite the two-step map `M_Q(𝔸) → Q(𝔸) → G(𝔸)` as the map
  of the composite.
