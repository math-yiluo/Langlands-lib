# Local-global compatibility of a packet system at the place of globalization

Module: `Langlands.Global.SplitBCLocalGlobalCompatibility` (namespace
`Langlands.Global.ClassicalMatrixModel`). Definitions only; nothing is proved.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic groups*,
AMS Colloquium Publications 61 (2013):

- Theorem 1.5.2 (p. 46): the decomposition of `L²_disc(G(F)\G(𝔸))` over the global parameters
  `ψ ∈ Ψ̃_2(G)`, whose summand of `ψ` is built from the global packet `Π̃_ψ` of (1.5.3) (p. 45),
  made of restricted tensor products of members of the local packets `Π̃_{ψ_v}` of
  Theorem 1.5.1 (p. 42). Hence every local
  component `π_v` of a discrete automorphic representation `π` with parameter `ψ` lies in the
  local packet of the localization `ψ_v`.
- §2.3, pp. 84–85, proof of Proposition 2.3.1: the representation `π̇_-` of Lemma 2.3.2 has a
  global parameter, and its normalizing factor at each place `v` is the one of the localized
  generic parameter `φ̇_v`. Theorem 1.5.2 is used there in degree `N_- < N`, at the place `u`
  where `π̇_{-,u} = π_-` is square integrable.

## The identifications `PacketPointIdentifications F b L`

A local packet system `L : LocalSystem (localWeilGroup F)` (module
`Langlands.Endoscopy.Classification.LocalSystem`) attaches to each key an abstract topological
group of points. `PacketPointIdentifications F b L` is the type of families `eL` that give, for
every `m` and every parameter `ψ` of the index `b.index m` (`Index.sp m` for `Sp_{2m}`,
`Index.oddSO m` for `SO_{2m+1}`; `SplitBC.Family.index`), a topological group isomorphism of
the group of the packet of `ψ` with `SplitBC.points b m F`. The same kind of isomorphism is the
argument `e` of `SplitBC.IsTemperedLeviParameter`.

## The predicate `IsLocalGlobalCompatible F b cGL L eL N`

Inputs: a `p`-adic field `F`, a family `b` (`Sp_{2m}` or `SO_{2m+1}`), a map `cGL` on
Weil–Deligne classes with values in classes of representations of the groups `GL_n(F)` (a
candidate local Langlands correspondence, as in `IsGLParameterOf`), the packet system `L`, the
identifications `eL`, and a degree bound `N`.

The predicate holds when, for every `m` whose index `b.index m` has standard degree `< N`
(`2m + 1` for `Sp_{2m}`, `2m` for `SO_{2m+1}`), the following holds. Let

1. `π` be an irreducible representation of `G_m(F) = SplitBC.points b m F` on `V`, square
   integrable modulo the center for a Haar measure `ν` on `G_m(F)/Z`
   (`IsSquareIntegrableModCenter`);
2. `K` be a number field, `u` a finite place of `K`, `eu : F ≃ K_u` a ring isomorphism that is a
   homeomorphism, `(T, i, hi, I, e, hc)` central split torus data of `splitBC K b m`, and
   `P ⊆ L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))`, `Tu : V → P` a globalization of `π` at `u`
   (`IsDiscreteGlobalization`, module `Langlands.Global.SplitBCDiscreteGlobalizationStatement`);
3. `D` be data for the cuspidal spectra of all `GL_n` over `K` and `Π̇_j ⊆ L²_cusp([GL_{N_j}])`
   (`j < r`) a generic global parameter of `P` away from `u` (`IsGenericGlobalParameter`, module
   `Langlands.Global.SplitBCGenericParameter`). This assumes every `N_j` is positive,
   the cuspidal summands are distinct and irreducible, their degrees sum to the
   standard degree `d`, and the standard Satake multisets match at all finite
   places other than `u`.
4. `σ_j` be, for every `j`, an irreducible admissible representation of `GL_{N_j}(F)` on `W_j`
   with a nonzero linear map `T_j : W_j → Π̇_j` with
   `T_j (σ_j(g) x) = Π̇_j(ι_u(eu(g))) (T_j x)`, where `ι_u` is the inclusion
   `GL_{N_j}(K_u) → GL_{N_j}(𝔸_K)` (`GeneralLinearCuspidalData.placeInclusion`); that is,
   `σ_j` is the component of `Π̇_j` at `u`.

Then there are a parameter `ψ` of `b.index m`, L-parameters `φ`, `φ₀` and `ρ_j` (`j < r`) with

- `RepresentsOccurrence`: through `eL m ψ`, `π` is isomorphic to the model of an occurrence of
  the packet of `ψ` in the table `L.table (b.index m).extension`;
- `RepresentsTemperedParameter`: `ψ` is the class of a tempered Arthur parameter whose
  restriction to Arthur coordinate one is `φ`;
- `φ(w, x) = φ₀(baseWeilEquiv F w, x)`: `φ₀` is the same parameter on the model
  `ClassicalReflection.Tower.base F` of the Weil group of `F`, as in
  `SplitBC.IsTemperedLeviParameter` and `IsTemperedStandardLiftAt`;
- For every `j`, `IsGLParameterOf` attaches `σ_j` by `cGL` to `ρ_j` through
  `baseWeilEquiv F`.
- `φ₀ ≅ ⊕_j ρ_j`: there are a bijection `(Σ j, Fin N_j) ≃ Fin d` (`d` the standard degree) and
  one `A ∈ GL_d(ℂ)` such that every value `A φ₀(t) A⁻¹` is the block diagonal matrix of the
  values `ρ_j(t)`, reindexed by the bijection. This is the finite-family form of
  `IsBlockSum` (module `Langlands.Endoscopy.Parameter.BlockSum`); the bijection exists only
  when `∑_j N_j = d`, which item 3 provides.

In Arthur's notation: `π̇_- = P` has the generic global parameter `ψ̇ = Π̇_1 ⊞ ⋯ ⊞ Π̇_r`, its
localization at `u` is `ψ̇_u = ⊕_j φ(Π̇_{j,u})`, and `π_- = π̇_{-,u}` lies in the packet of
`ψ̇_u`, which is tempered.

### The degrees in the general linear correspondence

The quantifiers range over every natural `r` and every `Nj : Fin r → ℕ`.
The implication applies to each family satisfying item 3. In particular,
if `hgen` is its `IsGenericGlobalParameter` hypothesis, `hgen.1 j` proves
`0 < Nj j` for each index. The correspondence takes a degree in `ℕ+`.
Thus the conclusion `∀ j (hj : 0 < Nj j), IsGLParameterOf F cGL ⟨Nj j, hj⟩ …`
can be applied at every index using `hj := hgen.1 j`. The choice of proof
is immaterial by proof irrelevance. No zero-degree cuspidal block is allowed.
The empty family has degree sum zero, so it is possible only in standard
degree zero. Conversely, in degree zero positivity rules out a nonempty
family. The occurrence and the single simultaneous block comparison still
apply in that case.

`SplitBCGenericGlobalizationStatement` supplies precisely the hypothesis
in item 3 for its witnesses. The universal quantifier over `σ_j` and `T_j`
allows any choice of their local realizations satisfying item 4.

## Why this is a property of a packet system and not a theorem about all of them

A `LocalSystem` is abstract: the groups of points, the representations of the packets and the
transfer relations are data, and `TemperedStandardLiftBelow` and
`ComponentTemperedPacketsBelow` (modules `ClassicalStandardLift`, `ClassicalTemperedPackets`)
pin only the side of the general linear groups. Transporting a packet system along the
automorphism of `G_m(F)` induced by a field automorphism `α` of `F` keeps all of these
predicates, but read through the same identifications `eL` its packets are the `α`-twists of the
original ones. So the conclusion of `IsLocalGlobalCompatible` can fail for a system that
satisfies them, and the predicate is a hypothesis on the one packet system `(L, eL)` that is
used in lower degree. For the packets of Arthur's Theorem 1.5.1 it holds by Theorem 1.5.2.

## Why the conclusion holds for Arthur's packets

Let `π`, `P`, `Π̇_j`, `σ_j` be as above and `ψ̇ ∈ Ψ̃_2(Ġ_m)` the global parameter of `P` given by
Theorem 1.5.2. At every finite `v ≠ u` the Satake parameter of `P` is that of `⊞_j Π̇_j`
(item 3), and at almost all `v` it is also that of `ψ̇`. By the classification of isobaric representations
(Jacquet–Shalika), `ψ̇` is generic with constituents `Π̇_1, …, Π̇_r`. Theorem 1.5.2 then puts
`π = π̇_u` in the packet of `ψ̇_u = ⊕_j φ(σ_j)`. Since `π` is square integrable modulo the center
and the packets of non-tempered generic parameters contain no tempered representation, `ψ̇_u` is
tempered.

## The places other than `u`

At the finite places `v ≠ u` no local packet system enters: the representations there are
spherical, and the content of Theorem 1.5.2 there is the equality of Satake parameters that
`IsGenericGlobalParameter` records. `SplitBCGenericGlobalizationStatement` states that a
globalization with such a parameter and with components `σ_j` at `u` exists. The archimedean
components are left unrestricted.
