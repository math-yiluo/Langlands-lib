# Globalization with a generic global parameter for split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, a strengthening of Arthur's Lemma 2.3.2 for the split
symplectic and odd special orthogonal groups. The discrete automorphic representation that
globalizes a square-integrable `π` comes with a generic global parameter, matched through
Satake parameters at every finite place other than `u`, and the `u`-components of the cuspidal
representations in that parameter.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013). The relevant results are
Lemma 2.3.2 (p. 84), Lemma 6.2.2 (§6.2, pp. 309–316), Corollary 3.4.3 and
Corollary 6.2.3 (pp. 316–317).

## The statement

`SplitBCGenericGlobalizationStatement` (namespace `Langlands.Global.ClassicalMatrixModel`) has
the hypotheses of `SplitBCDiscreteGlobalizationStatement` (module
`Langlands.Global.SplitBCDiscreteGlobalizationStatement`):

- `F : PadicField p`;
- `G(F) = SplitBC.points b n F`, which is `Sp_{2n}(F)` for `b = .sp` and `SO_{2n+1}(F)` for
  `b = .oddSO`;
- a representation `π` of `G(F)` on `V` that is irreducible and square integrable modulo the
  center for a Haar measure `ν` on `G(F)/Z(G(F))`.

Its conclusion: there are a number field `K`, a finite place `u` and a ring isomorphism
`eu : F ≃+* K_u` that is a homeomorphism in both directions, with the following property. For
every central split torus data `(T, i, hi, I, e, hc)` of `Ġ = splitBC K b n` (with the instances
of the Library's quotient `L²` spaces), there are a submodule `P` of
`L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` and a linear map `Tu : V → P` such that

1. `IsDiscreteGlobalization K b n T i hi I e hc u F eu heu heu' π P Tu`. So `P` is an
   irreducible closed invariant subspace, `Tu` is a nonzero `G(F)`-equivariant map through
   `G(F) ≅ Ġ(K_u)`, and the image of `Tu` is fixed by `integralSubgroup K b n v` at every finite
   place `v ≠ u`;
2. for every `D : ∀ m, GeneralLinearCuspidalData K m` (data for the cuspidal spectra of all
   `GL_m` over `K`, module `Langlands.Global.SplitBCGenericParameter`), there are `r`, positive degrees
   `N : Fin r → ℕ` and submodules `Pc j` of `(D (N j)).space` with
   - `IsGenericGlobalParameter K b n T i hi I e hc u P D r N Pc`. The `Pc j` are distinct
     irreducible cuspidal summands, `∑ N j` is the degree of the standard representation of the
     dual group, and at every finite `v ≠ u` the Satake parameters of `P` and of the `Pc j`
     match through the standard representation;
   - for every `j` there are a space `W` (in the universe of `V`), a representation `σ` of
     `GL_{N j}(F)` on `W`, and a linear map `Tj : W → Pc j`. `σ` is irreducible and admissible
     (`Langlands.IsAdmissible`, for the canonical topology of `F`), `Tj ≠ 0`, and
     `Tj (σ g y) = (D (N j)).action (placeInclusion K (N j) u (eu g)) (Tj y)`. Here `eu g` is `eu`
     applied to the matrix entries of `g`.

The data `D` enter only through the realization of the cuspidal spectra, so `P` and `Tu` are
chosen before `D`.

## How the statement follows from Arthur's results

In rank zero the local and global groups are trivial. Take the constant line,
with the empty parameter for `SO₁` and the trivial `GL₁` character for `Sp₀`.
For positive rank, Arthur's Lemma 6.2.2 constructs, for `π ∈ Π₂(G)`, global data `(Ḟ, Ġ, π̇)` and a place `u` with
`π̇_u ≅ π`, `π̇_v` spherical for a hyperspecial maximal compact subgroup at every
`v ∉ S_∞(u)`, and `π̇_v` in a discrete series packet in general position at the archimedean
places. Arthur proves the lemma with the simple trace formula and a pseudocoefficient of `π` at
`u` (pp. 309–316). In the proof (p. 313), Corollary 3.4.3 places `π̇` in the summand `L²_disc,ψ̇` of a
global parameter `ψ̇`. The condition at the archimedean places then forces `ψ̇ = φ̇` to be
generic (pp. 314–315). Ellipticity at `u` on p. 315 excludes repetitions and
distinct mutually dual pairs, as explained in `SplitBCGenericParameter`.
Clause 1 is Lemma 2.3.2 itself, as in the module
`Langlands.Global.SplitBCDiscreteGlobalizationStatement`.

For clause 2, write `φ̇ = Π̇_1 ⊞ ⋯ ⊞ Π̇_r` with distinct cuspidal `Π̇_j` of `GL_{N_j}(𝔸_K)` and
`∑ N_j = N`. These are self-dual, so their central characters are quadratic and trivial on
`A^+`, and they occur in the cuspidal spectra `(D (N j)).space`, with multiplicity one.
Corollary 6.2.3 says that `π̇_v` lies in the local packet `Π_{φ̇_v}` for every `v ≠ u`. At a
finite `v ≠ u`, `π̇_v` is spherical. The characterization of the packets by twisted
characters, applied to the spherical Hecke algebras (twisted fundamental lemma), then shows
that `φ̇_v` is unramified and that its Satake parameter is the image of that of `π̇_v`. Its
summands `φ̇_{j,v}` are then unramified, so each `Π̇_{j,v}` is spherical, with Satake
parameters whose union is the image of `c_v(π̇_v)`. The Hecke eigenvalue formulation of this
matching is `HasSphericalEigencharacter` (module `Langlands.Global.SphericalHeckeEigencharacter`),
and the identification of Satake parameters with coordinates is explained in
`SplitBCGenericParameter.md`.

The `u`-component of `Π̇_j` is the smooth irreducible admissible representation `Π̇_{j,u}` of
`GL_{N_j}(K_u)`, transported to `GL_{N_j}(F)` by `eu`. A nonzero equivariant map from it into
`Pc j` exists by the tensor product theorem. Conversely, an irreducible smooth `σ` with a
nonzero equivariant map into `Pc j` is isomorphic to `Π̇_{j,u}`. Its image consists of smooth
vectors for `GL_{N_j}(K_u)`, and on these vectors the restriction of `Pc j` to `GL_{N_j}(K_u)`
is a multiple of `Π̇_{j,u}`. So the conclusion determines `σ` up to isomorphism.

## Scope

- Only the split families `Sp_{2n}` and `SO_{2n+1}` are covered.
- The statement asserts nothing at the archimedean places. It does not assert that the `Π̇_j`
  are self-dual.
- The matching of Satake parameters is asserted at every finite place `v ≠ u`, not only at
  almost all places.
