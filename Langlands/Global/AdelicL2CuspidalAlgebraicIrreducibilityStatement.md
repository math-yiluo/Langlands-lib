# Algebraic irreducibility of the finite vectors of an irreducible cuspidal subspace

`Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityStatement` concerns a
connected reductive group `G` over a number field `F`, the canonical quotient `[G]`
with its canonical measure, and an irreducible closed invariant subspace `V` of
`L²([G])` contained in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`. It
says that the finite vectors of `V` form an irreducible `(𝔤, K_∞) × G(𝔸_f)`-module.

## Hypotheses

The hypotheses on `G`, `rho`, `hPD`, `K` and `V` are those of
`Langlands.Global.AdelicL2CuspidalClosureRecoveryStatement` and
`Langlands.Global.AdelicL2CuspidalJointAdmissibilityStatement`:

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d` (`hsmooth`).
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion.
- `hPD : ParabolicDynamicStatement` is the explicit argument used by
  `canonicalFullAEL2CuspidalSubmodule` in the construction of the cuspidal subspace; the
  Library theorem `Langlands.GroupScheme.parabolicDynamic` proves it.
- `K` is a maximal compact subgroup of `G(𝔸_F)`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite` of `G(F_∞)` into `G(𝔸_F)`.
- `V` is an irreducible closed invariant subspace
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`) for the right regular
  representation `canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`; `R` is the same
  representation by bounded operators (`canonicalL2BoundedRightAction`), and `π` its
  restriction to `G(F_∞)` along `ofInfinite`.

The relative dimension `d` determines the real Lie group structure on `G(F_∞)` used for
derivatives: `smoothChartedSpace F G hsmooth` is a charted space structure on `G(F_∞)`
modelled on the real vector space `smoothModel F d`, and `I = 𝓘(ℝ, smoothModel F d)`.
For `X` in `smoothModel F d`, the tangent space of `G(F_∞)` at the identity,
`lieDerivative I π X x` is the derivative at the identity, in the direction `X`, of the
orbit map `g ↦ π g x` into `L²([G])` (with Mathlib's convention that `mfderiv` is zero
where the map is not differentiable). The embedding `rho` and the integer `N` do not
occur in the conclusion.

`M` is a complex subspace of `L²([G])`, not assumed closed, with four properties:

- `M` lies in `V` and consists of finite vectors: every vector of `M` lies in
  `canonicalL2FiniteSubmodule hG K`, that is, its `K_∞`-translates span a
  finite-dimensional space and it is fixed by some open subgroup of `G(𝔸_f)`;
- `M` is stable under `R(k)` for every `k` in `K_∞`;
- `M` is stable under `R(l)` for every `l` in `G(𝔸_f)`, acting through `ofFinite`;
- `M` is stable under `lieDerivative I π X` for every `X` in `smoothModel F d`.

## Conclusion

`M` is zero or `M` is the space `V ⊓ canonicalL2FiniteSubmodule hG K` of all finite
vectors of `V`.

## Source

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 6.6.2,
printed p. 170 (PDF p. 184): for an irreducible unitary representation `V` of
`G(𝔸_F)` and `K = K_∞ K^∞` with `K^∞` compact open, the space `V_fin` of `K`-finite
vectors defined in (6.24) is admissible and irreducible as a
`(𝔤, K_∞) × G(𝔸_f)`-module (the convention is stated on printed p. 171, PDF p. 185).
The statement here is the irreducibility clause for an irreducible closed invariant
subspace `V` of the cuspidal part of `L²([G])`, with the finite vectors of
`canonicalL2FiniteSubmodule` as `V_fin`; a vector is `K^∞`-finite exactly when an open
subgroup of `G(𝔸_f)` fixes it. Stability under the real Lie derivatives is the same as
stability under the complexified Lie algebra `𝔤`, because `M` is a complex subspace.

In the proof of Getz and Hahn the clause comes from the archimedean correspondence
between closed invariant subspaces and submodules of the `(𝔤, K_∞)`-module, their
Theorems 4.4.9–4.4.10, printed p. 119 (PDF p. 134), quoted from Wallach, *Real
Reductive Groups I*, Theorems 3.4.11–3.4.12. In the present setting the closure of `M`
is a closed subspace of `V` whose finite vectors are exactly `M`
(`Langlands.Global.AdelicL2CuspidalClosureRecoveryStatement`), and irreducibility of `V`
forces this closure to be `0` or `V` once it is invariant under all of `G(𝔸_F)`.
Invariance under `G(F_∞)` combines the one-parameter commutation of
`Langlands.Global.AdelicL2BoundedInfinitesimalIntertwiningStatement`, the generation of
the identity component by one-parameter subgroups
(`Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement`) and the
decomposition `G(F_∞) = K_∞ G(F_∞)⁰`
(`Langlands.Global.InfiniteAdelicCompactComponentCoverageStatement`).

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
