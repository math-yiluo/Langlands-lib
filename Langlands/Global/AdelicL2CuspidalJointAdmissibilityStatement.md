# Joint admissibility of irreducible cuspidal subspaces of the canonical quotient

`Langlands.Global.AdelicL2CuspidalJointAdmissibilityStatement` concerns a connected
reductive group `G` over a number field `F`, the canonical quotient `[G]` with its
canonical measure, and an irreducible closed invariant subspace `V` of `L²([G])`
contained in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`.

## Hypotheses

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d`.
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion, so `rho` embeds `G` as a closed subgroup of `GL_N`.
- `hPD : ParabolicDynamicStatement` is a proof of the theorem that the parabolic
  subgroups of a connected reductive group over a field are exactly the dynamic
  subgroups `P(χ)` of its cocharacters (Milne, Theorem 25.1). It is an explicit argument
  of `canonicalFullAEL2CuspidalSubmodule`, which uses it in the construction of the
  cuspidal subspace from the constant terms along proper parabolic subgroups. The Library
  theorem `Langlands.GroupScheme.parabolicDynamic` proves `ParabolicDynamicStatement`, so
  this hypothesis can always be discharged.
- `K` is a subgroup of `G(𝔸_F)` that is maximal among compact subgroups
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite` of the points over the product of the
  archimedean completions of `F`.

The embedding `rho`, the smoothness and the integer `N` do not occur in the conclusion.
They have the same form as in
`Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessStatement`.

## Conclusion

Fix an open subgroup `L` of `G(𝔸_f)` and a homomorphism `τ` from `K_∞` to the complex
square matrices of size `m`. The statement asserts that the tuples `x_1, …, x_m` of
vectors of `V` which are fixed by `L` and satisfy `R(k) x_i = ∑_j τ(k)_{ji} x_j` for
every `k` in `K_∞` form a finite-dimensional subspace of the `m`-fold product of
`L²([G])`. Such a tuple is the same as the list of images of the standard basis vectors
under a `K_∞`-equivariant linear map from `ℂ^m`, with `K_∞` acting through `τ`, to the
`L`-fixed vectors of `V`. No continuity of `τ` is assumed.

## Source and derivation

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), define
admissibility in Definition 4.4.4, printed p. 115 (PDF p. 130), by the finite dimension
of the isotypic subspace `V(σ)` for each irreducible type `σ` of the compact group.
Theorem 6.6.2, printed pp. 170–171 (PDF pp. 184–185), asserts that the space of
`K`-finite vectors of an irreducible unitary representation of `G(𝔸_F)` is admissible;
its proof bounds, around (6.25), the space `V_fin(σ)^{K^∞}` for a `K_∞`-type `σ` and a
compact open subgroup `K^∞` of `G(𝔸_f)`.

The statement here is a derived form of that finiteness for the irreducible
subrepresentations of the cuspidal part of `L²([G])`, with two changes: the level is an
arbitrary open subgroup `L`, and the isotypic subspace is replaced by the space of
equivariant tuples for an arbitrary matrix representation `τ`. It follows from the
source as follows. The open subgroup `L` contains a compact open subgroup `L₀`
(`Langlands.Global.finiteAdelicGroupCompactOpenBasis`), and an `L`-fixed vector is
`L₀`-fixed. The coordinates of an equivariant tuple span a `K_∞`-invariant subspace of
`V^{L₀}` which is a quotient of `ℂ^m` with the action of `τ`. On this finite-dimensional
subspace `K_∞` acts continuously, by the continuity of the orbits of the right
translation action, and unitarily, so the subspace is a direct sum of continuous
irreducible `K_∞`-types; by the Jordan–Hölder theorem each of them is isomorphic to one
of the finitely many composition factors of `τ`. Hence every coordinate of every
equivariant tuple lies in the sum of the spaces `V(σ)^{L₀}` over this finite set of
types `σ`, which is finite dimensional by (6.25), and the tuples lie in the `m`-th power
of that finite-dimensional space.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
