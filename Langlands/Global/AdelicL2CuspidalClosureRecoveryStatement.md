# Finite vectors of the closure of a stable module of finite cuspidal vectors

`Langlands.Global.AdelicL2CuspidalClosureRecoveryStatement` concerns a connected
reductive group `G` over a number field `F`, the canonical quotient `[G]` with its
canonical measure, and an irreducible closed invariant subspace `V` of `L²([G])`
contained in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`.

## Hypotheses

The hypotheses on `G`, `rho`, `hPD`, `K` and `V` are those of
`Langlands.Global.AdelicL2CuspidalJointAdmissibilityStatement`:

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d`.
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion.
- `hPD : ParabolicDynamicStatement` is the explicit argument used by
  `canonicalFullAEL2CuspidalSubmodule` in the construction of the cuspidal subspace; the
  Library theorem `Langlands.GroupScheme.parabolicDynamic` proves it.
- `K` is a maximal compact subgroup of `G(𝔸_F)`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite`.
- `V` is an irreducible closed invariant subspace
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`) for the right regular
  representation `canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`, and `R` is the same
  representation by bounded operators (`canonicalL2BoundedRightAction`).

The embedding `rho`, the smoothness and the integer `N` do not occur in the conclusion.

`M` is a complex subspace of `L²([G])`, not assumed closed, with three properties:

- `M` lies in `V` and consists of finite vectors: every vector of `M` lies in
  `canonicalL2FiniteSubmodule hG K`, that is, its `K_∞`-translates span a
  finite-dimensional space and it is fixed by some open subgroup of `G(𝔸_f)`;
- `M` is stable under `R(k)` for every `k` in `K_∞`;
- `M` is stable under `R(l)` for every `l` in `G(𝔸_f)`.

No stability under the Lie algebra of `G(F_∞)` is assumed.

## Conclusion

The finite vectors of the closure of `M` are exactly the vectors of `M`:
`M.topologicalClosure ⊓ canonicalL2FiniteSubmodule hG K = M`.

## Source and derivation

For an admissible Hilbert representation of a real reductive group, the closed
invariant subspaces correspond to the submodules of its `(𝔤, K)`-module, the
correspondence sending a closed subspace to its `K`-finite vectors and a submodule to
its closure. Getz and Hahn, *An Introduction to Automorphic Representations* (2024),
use this correspondence in Theorems 4.4.9 and 4.4.10, printed p. 119 (PDF p. 134): an
admissible Hilbert representation is irreducible exactly when its `(𝔤, K)`-module is,
and infinitesimally equivalent irreducible unitary representations are unitarily
equivalent. They quote these from Wallach, *Real Reductive Groups I*, Theorems 3.4.11
and 3.4.12.

The statement here is the half "the finite vectors of the closure of a submodule are
the submodule" of that correspondence, in the adelic setting: the compact group is
`K_∞`, and the finite level is handled by stability under `G(𝔸_f)`. The admissibility it
needs is the finiteness of the `K_∞`-types at a compact open level of `G(𝔸_f)`, which
Getz and Hahn prove for irreducible unitary representations of `G(𝔸_F)` in Theorem 6.6.2
and (6.25), printed pp. 170–171 (PDF pp. 184–185), and which
`Langlands.Global.AdelicL2CuspidalJointAdmissibilityStatement` states for `V`. The
derivation from it is the abstract recovery theorem
`Langlands.Archimedean.CompactFiniteClosureRecoveryStatement`, applied to `K_∞` and to
a compact open subgroup of `G(𝔸_f)` fixing the given vector.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
