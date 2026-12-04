# Analytic inputs to Matsushima's decomposition for the norm-one group

`Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs` states four results about a
discrete subgroup `Δ` of the norm-one group `G¹ = HarrisUnitaryGroup n I d` with compact
quotient `Δ \ G¹`. The file states them and does not prove them. They are the analytic
results behind Matsushima's decomposition `HarrisUnitaryMatsushimaSpectrumStatement`
(module `HarrisUnitaryMatsushimaSpectrum`), in the form of Borel–Wallach, *Continuous
cohomology, discrete subgroups, and representations of reductive groups*, 2nd ed., Chapter VII,
§3. The other ingredients of that decomposition are proved in `HarrisUnitarySmoothDifferential`:

- right translation is differentiable in the square mean;
- closed invariant subspaces are stable under the Lie action;
- covariance and unitarizability;
- the construction `HarrisUnitaryMatsushimaSummand.ofHilbert`.

## Setting and notation

All four statements use the following notation.

- `S∞ = harrisUnitarySmoothQuotient n I d Δ` is the space of smooth functions on the left
  quotient.
- `R∞ = harrisUnitarySmoothCompactAction n I d Δ` is right translation by the compact group
  `K = harrisUnitaryCompact n I d`.
- `π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞` is a Lie action that differentiates right translation along
  tangent curves (`IsHarrisUnitarySmoothQuotientDifferential`).
- `L : HarrisUnitaryQuotientL2 n I d Δ` is a square-integrable realization. It consists of a
  finite measure on the quotient, a unitary right regular representation `L.rightAction` on
  `L²`, and an injective equivariant embedding `L.smoothEmbedding : S∞ → L²`.

Each statement begins with the hypothesis `1 < n` of the target statement. It quantifies over
the discrete cocompact subgroup `Δ`, over `π` where `π` occurs, and over every realization `L`
where `L` occurs. Coefficients are a finite-dimensional complex representation `ρ` of `G¹`
with differential `ξ` (`IsHarrisUnitaryDifferential ρ ξ`). The group `K` acts on them through
`ρ.comp K.subtype`. The relative cohomology is the Library's
`HarishChandraPair.tensorCohomology` for the pair `harrisUnitaryStabilizerPair n I d`.

## The statements

**`HarrisUnitarySmoothProjectionStatement` (smooth projections).** Let `H` be a closed
subspace of `L²` invariant under `L.rightAction`. For every smooth function `f` there is a
smooth function `h` with `L.smoothEmbedding h ∈ H` and
`L.smoothEmbedding f - L.smoothEmbedding h ∈ Hᗮ`. In other words, the orthogonal projection
onto `H` maps the class of a smooth function to the class of a smooth function.

*Source.* Borel–Wallach VII.3.1, printed p. 143, shows that the smooth vectors of the right
regular representation on `L²(Γ\G)` are the smooth functions, topologically
(`(I₂(E))^∞ = I^∞(E)`, from III.7.9). The orthogonal projection onto a closed invariant
subspace commutes with right translation, so it preserves smooth vectors.

**`HarrisUnitaryHarishChandraStatement` (Harish-Chandra's theorems).** Let `H` be a nonzero
closed invariant subspace whose only closed invariant subspaces are `0` and `H`. Its constituent
is `harrisUnitaryConstituent L H`: the compact-finite smooth functions whose class lies in `H`.
With the restricted compact action `harrisUnitaryRestrictCompact` and the restricted Lie action
`BGChase.restrictLie π`, the constituent is irreducible (`IsIrreducibleGKModule`) and
admissible (`IsAdmissibleGKModule`). The stability proofs needed to restrict the two actions
are `harrisUnitaryConstituent_compact` and `harrisUnitaryConstituent_lie`, from
`HarrisUnitarySmoothDifferential`.

*Sources.* The norm-one group `G¹` with its maximal compact subgroup `K` is a real reductive
group in the sense of Wallach, *Real reductive groups I*, and the statement rests on
Wallach's Theorems 3.4.10 and 3.4.11.

- Wallach §3.3.5, printed p. 81, defines the underlying `(𝔤, K)`-module `H_K` of a Hilbert
  representation: the algebraic direct sum, over the irreducible representations `γ` of `K`,
  of the spaces `H(γ) ∩ H^∞` of smooth vectors in the isotypic components `H(γ)`. The same
  section notes that each `H(γ) ∩ H^∞` is dense in `H(γ)`.
- Wallach, Theorem 3.4.9, printed p. 85, shows that the vectors of `H_K` are analytic when
  the Casimir element acts on `H_K` in a locally finite way. This applies to an irreducible
  unitary representation, because by Wallach, Lemma 1.6.5, printed p. 34, the Casimir
  element, which is invariant under `Ad(G¹)`, then acts on the smooth vectors by a scalar.
- Wallach, Theorem 3.4.10, printed p. 85: an irreducible unitary representation is
  admissible, that is, every `H(γ) ∩ H^∞` is finite-dimensional. Its proof uses 3.4.9.
- Wallach, Theorem 3.4.11, printed pp. 85–86: an irreducible unitary representation is
  infinitesimally irreducible, that is, `H_K` is an irreducible `(𝔤, K)`-module.

The constituent is identified with `H_K` as follows. A finite-dimensional dense subspace of
`H(γ)` is all of `H(γ)`, so by admissibility every compact-finite vector of `H` is smooth. By
the source of the previous statement, smooth vectors of `L²` are classes of smooth functions.
Hence the classes of the functions in `harrisUnitaryConstituent L H` are exactly the vectors
of `H_K`.

For comparison, Knapp–Vogan, *Cohomological induction and unitary representations*,
printed pp. 4–6, prove the same results for a connected semisimple group with finite center:
an irreducible unitary representation is quasisimple (Theorem 0.2), hence admissible
(Theorem 0.3), its compact-finite vectors in finite-dimensional isotypic components are smooth,
and the closed invariant subspaces correspond to the `(𝔤, K)`-submodules of the compact-finite
vectors (Theorem 0.4). The group `G¹` has a compact central torus of positive dimension, so it
is outside that setting, and Wallach's theorems are the ones that apply to it.

**`HarrisUnitarySmoothCohomologyFiniteStatement` (finiteness).** For every finite-dimensional
coefficient representation `(ρ, ξ)` and every degree `q`, the relative cohomology
`H^q(𝔤, K; S∞ ⊗ W)` is a finite-dimensional complex vector space.

*Sources.* Borel–Wallach VII.2.7, printed p. 142, identifies `H^q(𝔤, K; C^∞(Γ\G) ⊗ E)` with
the cohomology `H^q(Γ; E)` of the discrete subgroup when `E` is a finite-dimensional
representation of `G`. Borel–Wallach VII.3.2(6), printed p. 144, states
`dim H^*(Γ; E) < ∞` for cocompact `Γ`, but only for the coefficients of VII.3.1, which are
unitary on `Γ`. The coefficient representation `W` here is an arbitrary finite-dimensional
representation of `G¹`, so the finiteness is obtained from VII.2.7 and VII.2.2(1)–(2) through
a torsion-free subgroup of finite index. This argument is uniform in `Δ` and `W`:

- `Δ` is finitely generated, because it is a discrete subgroup with compact quotient. The
  group `G¹` is linear: it is a group of units of the finite-dimensional complex algebra
  `HarrisUnitaryLieAlgebra n I`. By Selberg's lemma `Δ` has a torsion-free subgroup of
  finite index, and the normal core of that subgroup is a torsion-free normal subgroup `Δ'`
  of finite index. It is again discrete with compact quotient.
- Borel–Wallach VII.2.2(2), printed p. 140, gives `H^q(Δ; W) ≅ H^q(Δ'; W)^{Δ/Δ'}` over `ℂ`.
- `Δ'` acts freely and properly on the contractible symmetric space `X = G¹/K`, so `Δ'\X` is
  a manifold, compact because `Δ'\G¹` is compact. By Borel–Wallach VII.2.2(1), `H^q(Δ'; W)`
  is the cohomology of `Δ'\X` with coefficients in a local system with fibre `W`. It is
  finite-dimensional because `Δ'\X` is compact and has a finite triangulation.

For `Δ` itself, the sheaf on `Δ\X` descended from `W` has stalk `W^{Δ_x}` at the image of
`x`, where `Δ_x` is the finite stabilizer of `x` in `Δ`. Its rank can vary from point to
point, so it need not be a local system; for trivial coefficients it is the constant local
system. The passage to `Δ'` avoids this distinction.

In the Library, `HarrisUnitarySmoothGroupCohomologyStatement` (module
`HarrisUnitarySmoothQuotient`) states the comparison with group cohomology for this quotient.

**`HarrisUnitarySmoothSeparationStatement` (separation of coboundaries).** Let
`H : J → Submodule ℂ (Lp ℂ 2 L.measure)` be a family of closed invariant subspaces forming a Hilbert sum (`IsHilbertSum`). Let
`p j : S∞ →ₗ S∞` be linear maps with `L.smoothEmbedding (p j f) ∈ H j` and
`L.smoothEmbedding f - L.smoothEmbedding (p j f) ∈ (H j)ᗮ`, so that `p j` realizes the
orthogonal projection onto `H j` on smooth functions. Fix coefficients `(ρ, ξ)` and a degree
`q` such that `H^{q+1}(𝔤, K; S∞ ⊗ W)` is finite-dimensional. Let `c` be a cocycle of degree
`q + 1` in `HarishChandraPair.cocycles` for `R∞ ⊗ ρ|_K` and `lieTensorRepresentation π ξ`.
Suppose that, for every `j`, the projected cocycle `(p j ⊗ 1) ∘ c`
(`((p j).rTensor W).compAlternatingMap c`) is the Chevalley–Eilenberg differential of a
cochain of degree `q`. Then `c` itself is the differential of a cochain of degree `q`.

*Source.* Borel–Wallach, Lemma VII.3.3 and its proof, printed p. 144. Finite-dimensionality of
the cohomology makes the coboundaries a closed subspace of the cocycles in the Fréchet
topology of smooth vectors. A cocycle is the limit of its projections onto the finite partial
sums of the decomposition. Each such projection is a finite sum of coboundaries by
hypothesis. Borel–Wallach assume that each summand is irreducible with vanishing cohomology.
The proof only uses that the projections onto finite partial sums are coboundaries, and that
is what the hypothesis on `(p j ⊗ 1) ∘ c` gives. The finite-dimensionality hypothesis is the
conclusion of `HarrisUnitarySmoothCohomologyFiniteStatement` in degree `q + 1`. It is kept as
a hypothesis, as in Borel–Wallach.

## Use

By a theorem of Gelfand and Piatetski-Shapiro (Borel–Wallach VII.3.1(2), printed p. 143),
`L²(Γ\G)` is a Hilbert direct sum of irreducible closed invariant subspaces. For such a
decomposition of a realization `L`, the four statements give the target as follows:

- the first statement gives the smooth projections onto the summands;
- the second makes every summand into a `HarrisUnitaryMatsushimaSummand`, through
  `HarrisUnitaryMatsushimaSummand.ofHilbert`;
- the last two give the finiteness and the separation of coboundaries that identify the
  cohomology of the smooth functions with the algebraic direct sum of the cohomologies of
  the summands, as in the proof of Borel–Wallach VII.3.2.
