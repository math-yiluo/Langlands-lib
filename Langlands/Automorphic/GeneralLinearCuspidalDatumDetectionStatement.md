# Detection of the noncuspidal spectrum of `GL_n` by cuspidal data

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionStatement` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It states, as the proposition
`GeneralLinearCuspidalDatumDetectionStatement`, one consequence of the decomposition of `L²`
along cuspidal data (Langlands; Arthur, Lemma 6). It does not prove it.

## Statement

Let `F` be a number field, `r : ℕ`, and `y` a vector of canonical `L²([GL_{r+1}])`, the space
`L²` of `GL_{r+1}(F) \ GL_{r+1}(𝔸)` modulo the positive split centre `A_G`, for the canonical
measure (`RestrictionSplitCentre.canonicalMeasure`). Suppose that `y` is orthogonal to every
vector of the packet space `cuspidalDatumPacketSpace F r d hd S` of every datum with these
properties:

- the number of blocks `k` satisfies `1 < k`, so that the block parabolic is proper;
- the blocks have sizes `d j + 1`, with `hd : ∑ j, (d j + 1) = r + 1`;
- `S j` is a cuspidal realization of `GL_{d j + 1}` (`CuspidalOperatorRealization F (d j)`),
  trivial on the positive split centre of its block (`CuspidalPairPoles.IsTrivialOnSplitCentre`).

Then `y` lies in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`: the classes whose
constant terms along all proper parabolic subgroups vanish almost everywhere.

The packet space of a datum is the closed span of the classes of the pseudo-Eisenstein packets
`∑_{γ ∈ P(F) \ GL_{r+1}(F)} h₀(proj H(γ g)) φ(γ g)` of the sections `φ` of the datum and the
smooth compactly supported profiles `h₀` of the height modulo the centre
(`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`).

## Relation to the literature

J. Arthur, *Eisenstein series and the trace formula*, Corvallis 1977, Part 1, Proc. Sympos. Pure
Math. 33 (1979), pp. 253–274 (`arthur-1979-eisenstein-series-trace-formula`; SHA-256 of the
volume `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`), p. 257 (PDF p. 250).
For a reductive group `G` over `ℚ`, Arthur considers the triples `χ = (𝒫, 𝒱, W)` of an
associated class `𝒫` of standard parabolic subgroups, a compatible family `𝒱 = {V_P}` of
eigenspaces of cusp forms on the Levi subgroups `M_P` for the centre of the enveloping algebra,
and an irreducible representation `W` of `K`. For `P ∈ 𝒫`, the finite-dimensional space
`ℋ_{P,χ}` consists of the functions on `N(𝔸) M(ℚ) A_P(ℝ)⁰ \ G(𝔸)` whose `K`-translates are
matrix coefficients of `W` and whose `M(𝔸)`-slices lie in `V_P`. For a Paley–Wiener function
`Φ` with values in `ℋ_{P,χ}`, the function `ψ(x) = ∫_{Re λ = λ₀} exp⟨λ + ρ_P, H_P(x)⟩ Φ(λ, x) dλ`
is compactly supported in the `A_P(ℝ)⁰`-variable. **Lemma 6**: the series
`θ_ψ(x) = ∑_{δ ∈ P(ℚ) \ G(ℚ)} ψ(δ x)` converges absolutely and lies in `L²(G(ℚ) \ G(𝔸))`; with
`L²_χ` the closed span of these `θ_ψ`, there is an orthogonal decomposition
`L² = ⊕_χ L²_χ`. For `𝒫 = {G}` the space `L²_χ` consists of cusp forms (pp. 256–257).
Mœglin and Waldspurger quote this decomposition in the Introduction of *Le spectre résiduel de
GL(n)*, p. 605 (`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`), citing Langlands, p. 95,
and Arthur, lemme 6.

The statement follows from Lemma 6 applied to the restriction of scalars of `GL_{r+1}` from `F`
to `ℚ`, by the following steps. None of them is proved in this module.

1. The standard parabolic subgroups over `ℚ` are the block parabolics of `GL_{r+1}` over `F`,
   and `A_P(ℝ)⁰` acts in block `j` by the positive scalars of `GL_{d j + 1}` at the archimedean
   places. Arthur's functions are invariant under `A_P(ℝ)⁰`, so their slices are cusp forms
   trivial on the positive split centre of every block.
2. The `K`-finite cusp forms in `V_P` are finite sums of vectors of irreducible cuspidal
   representations `⊗_j π_j` of `M(𝔸)`. Their spaces of `K`-finite vectors are spanned by products
   of forms of irreducible cuspidal subspaces `S j` of the blocks, each trivial on the positive
   split centre of its block. So `exp⟨ρ_P, H_P⟩ Φ(λ, ·)` is a finite sum of sections of such data,
   and `ψ` is a finite sum of products of sections with compactly supported smooth functions of
   `H_P`.
3. Lemma 6 is stated on `G(ℚ) \ G(𝔸)`. Separating the variable in `A_G(ℝ)⁰ ≅ ℝ_{>0}` gives the
   same decomposition of `L²` modulo `A_G(ℝ)⁰`, with profiles that are functions of the height
   modulo the centre. Then `θ_ψ` is a finite sum of packets of data as in the hypothesis, with
   `k > 1` blocks when `P ≠ G`.
4. If `y` is orthogonal to these packet spaces, it is orthogonal to `L²_χ` for every `χ` with
   `𝒫 ≠ {G}`. By the orthogonal decomposition, `y` lies in the sum of the `L²_χ` with
   `𝒫 = {G}`, which is the space of cusp forms, the closed cuspidal subspace.

The restriction to data with every `S j` trivial on the positive split centre of its block
loses nothing. A twist `S j ⊗ |det|^{s_j}` with `∑_j (d j + 1) s_j = 0` changes the packets only
through their profiles. Data whose product of central characters is nontrivial on `A_G` have
zero packet space (see `Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`). These remarks
are explanatory.

The Library's `Langlands.Global.SpectralDecompositionStatement` (module
`Langlands.Global.AdelicSpectralDecompositionStatement`) concerns the coarser decomposition of
`L²` along associated classes of parabolic subgroups, by wave packets of Eisenstein series. It
does not separate the cuspidal data inside a class.
