# Globalization with a generic global parameter for quasi-split `SO_{2m+2}`

This module states, without proof, a strengthening of Arthur's Lemma 2.3.2 for the quasi-split
even special orthogonal groups. The discrete automorphic representation that globalizes a
square-integrable `π` comes with a generic global parameter matched at every finite place other
than `u`, and with the `u`-components of the cuspidal representations in that parameter.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013). The relevant results are
Lemma 2.3.2 (p. 84), Lemma 6.2.2 (§6.2, pp. 309–310), Corollary 3.4.3 and
Corollary 6.2.3 (pp. 316–317).

## The statement

`EvenOrthogonalGenericGlobalizationStatement` (namespace
`Langlands.Global.EvenOrthogonalGroupScheme`, universe parameters `u w uP uA`) has the hypotheses
of `EvenOrthogonalDiscreteGlobalizationStatement` (module
`Langlands.Global.EvenOrthogonalDiscreteGlobalizationStatement`):

- `F : PadicField p`, `m : ℕ` and a unit `d_u` of `F`. When `m = 0` require
  `¬ IsSquare d_u.val`. This retains the compact norm-one torus and excludes
  split `SO₂`, in accord with the simple elliptic data of §1.2, p. 12.
- `G(F) = EvenOrthogonal.MatrixModel.points m d_u`, the quasi-split special orthogonal group
  `SO_{2m+2}(F)` of discriminant `d_u`;
- a representation `π` of `G(F)` on `V` that is irreducible and square integrable modulo the
  center for a Haar measure `ν` on `G(F)/Z(G(F))`.

Its conclusion: there are a number field `K`, a finite place `u`, a ring isomorphism
`eu : F ≃+* K_u` that is a homeomorphism in both directions, a unit `d` of `K`, a unit `a` of `F`
with `eu (d_u a²) = d`, and subgroups `Kf v` of `Ġ(K_v)`, `Ġ = evenSO K m d`, such that

- `IsPlaceSpecialMaximalCompact m d v (Kf v)` for every finite `v ≠ u` (module
  `Langlands.Global.EvenOrthogonalSpecialCompact`);
- `Kf v = integralSubgroup K m d v` for all but finitely many `v`;
- for every central split torus data `(T, i, hi, I, e, hc)` of `Ġ` (with the instances of the
  Library's quotient `L²` spaces), there are a submodule `P` of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` and a
  linear map `Tu : V → P` such that
  1. `IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu`. So `P` is
     an irreducible closed invariant subspace, `Tu` is a nonzero `G(F)`-equivariant map through
     `scaledPointsHomeomorph : G(F) ≃ Ġ(K_u)`, and the image of `Tu` is fixed by `Kf v` at every
     finite place `v ≠ u`;
  2. for every `D : ∀ n, GeneralLinearCuspidalData K n` (data for the cuspidal spectra of all
     `GL_n` over `K`, module `Langlands.Global.SplitBCGenericParameter`), there are `r`, positive degrees
     `N : Fin r → ℕ` and submodules `Pc j` of `(D (N j)).space` with
     - `IsGenericGlobalParameter K m d T i hi I e hc u Kf P D r N Pc` (module
       `Langlands.Global.EvenOrthogonalGenericParameter`). The `Pc j` are distinct irreducible
       cuspidal summands with `∑ N j = 2m + 2`. At every finite `v ≠ u` the Satake parameters of
       `P` (for `Kf v`) and of the `Pc j` match through the standard representation where the
       discriminant character is unramified. Where it is ramified, the parameters of the
       components of the `Pc j` at `v` under every full local Langlands correspondence for the
       general linear groups add up to `X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ η_v`, for the Satake parameter `t` of
       `P` at `v`;
     - for every `j` there are a space `W` (in the universe of `V`), a representation `σ` of
       `GL_{N j}(F)` on `W`, and a linear map `Tj : W → Pc j`. `σ` is irreducible and admissible
       (`Langlands.IsAdmissible`, for the canonical topology of `F`), `Tj ≠ 0`, and
       `Tj (σ g y) = (D (N j)).action (placeInclusion K (N j) u (eu g)) (Tj y)`. Here `eu g` is
       `eu` applied to the matrix entries of `g`.

The universes `uP` and `uA` are those of the full local Langlands correspondences
(`Langlands.Correspondence.FullMap`) quantified over in `IsGenericGlobalParameter`. The data `D`
enter only through the realization of the cuspidal spectra, so `P` and `Tu` are chosen before
`D`.

## How the statement follows from Arthur's results

Arthur's Lemma 6.2.2 constructs, for `π ∈ Π₂(G)`, global data `(Ḟ, Ġ, π̇)` and a place `u` with
`π̇_u ≅ π`. Arthur proves the lemma with the simple trace formula and a pseudocoefficient of `π`
at `u` (pp. 310–316). In the proof (p. 313), Corollary 3.4.3 places `π̇` in the summand
`L²_disc,ψ̇` of a global parameter `ψ̇`. The condition at the archimedean places then forces
`ψ̇ = φ̇` to be generic (pp. 314–315). The first three parts of the conclusion, with clause 1, are
Lemma 2.3.2 in the form of the module
`Langlands.Global.EvenOrthogonalDiscreteGlobalizationStatement`. There the global discriminant
`d` agrees with `d_u` up to the square `a²` at `u`, and the subgroups `Kf v` are special maximal
compact subgroups, hyperspecial at almost all places.

For clause 2, write `φ̇ = Π̇_1 ⊞ ⋯ ⊞ Π̇_r` with distinct cuspidal `Π̇_j` of `GL_{N_j}(𝔸_K)`,
positive `N_j` (§1.4, (1.4.1), p. 27) and
`∑ N_j = 2m + 2`. These are self-dual, so their central characters are quadratic and trivial on
`A^+`, and they occur in the cuspidal spectra `(D (N j)).space`, with multiplicity one.
Corollary 6.2.3 says that `π̇_v` lies in the local packet `Π_{φ̇_v}` for every `v ≠ u`.

- At a finite `v ≠ u` where the discriminant character `η_v` is unramified, `π̇_v` is spherical
  for `Kf v`. The characterization of the packets by twisted characters, applied to the spherical
  Hecke algebras (twisted fundamental lemma), shows that `φ̇_v` is unramified and that its Satake
  parameter is the image of that of `π̇_v`. Its summands `φ̇_{j,v}` are then unramified, so each
  `Π̇_{j,v}` is spherical, with Satake parameters whose union is the image of `c_v(π̇_v)`.
- At a finite `v ≠ u` where `η_v` is ramified, `π̇_v` has a nonzero vector fixed by the special
  maximal compact subgroup `Kf v`, so it is a constituent of the representation induced from an
  unramified character `χ_t ⊗ 1` of the minimal Levi subgroup `GL_1^m × SO_2`. The parameter of
  its packet is `X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ η_v`, and Corollary 6.2.3 identifies it with
  `φ̇_v = ⊕_j φ_{Π̇_{j,v}}`, where `φ_{Π̇_{j,v}}` is the parameter of `Π̇_{j,v}` under the local
  Langlands correspondence for `GL_{N_j}`.

The Hecke eigenvalue formulation of these localizations is `HasSphericalEigencharacter` (module
`Langlands.Global.SphericalHeckeEigencharacter`). The identification of Satake parameters with
coordinates is explained in `EvenOrthogonalGenericParameter.md`.

The `u`-component of `Π̇_j` is the smooth irreducible admissible representation `Π̇_{j,u}` of
`GL_{N_j}(K_u)`, transported to `GL_{N_j}(F)` by `eu`. A nonzero equivariant map from it into
`Pc j` exists by the tensor product theorem. Conversely, an irreducible smooth `σ` with a
nonzero equivariant map into `Pc j` is isomorphic to `Π̇_{j,u}`. Its image consists of smooth
vectors for `GL_{N_j}(K_u)`, and on these vectors the restriction of `Pc j` to `GL_{N_j}(K_u)`
is a multiple of `Π̇_{j,u}`. So the conclusion determines `σ` up to isomorphism.

## Scope

- Only the special orthogonal groups `SO_{2m+2}` are covered, not the full orthogonal groups.
- The statement asserts nothing at the archimedean places. It does not assert that the `Π̇_j`
  are self-dual.
- The matching is asserted at every finite place `v ≠ u`, not only at almost all places.
