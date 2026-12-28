# From global blocks to the ordinary discrete comparison

`LateHeckeFibreStatement` gives the comparison at the stage of Arthur,
*The Endoscopic Classification of Representations*, §7.4, p. 418,
(7.4.7) and the spectral expansion below it, and Mok, *Endoscopic
classification of representations of quasi-split unitary groups*, §8.4,
pp. 238–239, (8.4.2)–(8.4.3). It retains the individual stable contributions
in the endoscopic sum. Replacing these by their stable multiplicity
formulas is a further step.

## Parameters and their labels

Use number fields $K/F$ in the universes of `HeckeParameter`, a system
`A` of ambient cuspidal classes with duality, and ambient parameter data
$P$ of standard degree $N$. A `Late.CuspidalEmbedding` for an automorphism
$c$ of $K$ embeds the fixed cuspidal classes of `GlobalPacket` into `A`
rank by rank, with dual-fixed image. Its `relabel` permits composition with
a `HeckeRelabel` commuting with duality. The map `block` leaves both
dimensions unchanged. The resulting `parameter` of a degree $N$ block
system $s$ is a self-dual linear parameter $\psi$. The conclusion includes
its ellipticity.

For a globalization with this field, take $s$ to be its `blocks` and
use its `degree` equality. The application must choose the appropriate
field, automorphism and embedding, including any character twist, and
identify the Hecke labels with the arithmetic ones. An abstract injective
map preserving duality alone does not establish those identifications.

## Comparison

The hypotheses on the lower degrees and ambient classes are `R.Below N`,
`P.Separates` and injectivity of `P.c`. On the source group assume the
preliminary stabilization `B.Stabilizes I U L` at nonnegative radii, the
ordinary normalization of the Levi data with trivial split height, common
norms across levels, the character and fullness properties of the joint
selections, and a counted resolution of the canonical discrete spectrum.

The conclusion supplies invariant and stable class expansions `C` and
`C'` and stable level expansions `U'` with `B.Expansions`. They work
simultaneously for every transfer to the ambient stage. For each such
transfer, write $q$ for its map of classes. The result gives `B.Specializes`
and the following implication at the radius and class of $\psi$. Assume
the fixed-radius trace formula `H.AtRadius` and the inducing data
factorization `H.Sources` at every admissible level. Then
`Late.Evaluation` holds for these same expansions.

In detail, the form `P.form q C ψ` is the trace of the canonical operator
compressed to the discrete space in this fibre. Each global isotypic
part $a$ in `D.parts` has positive integer multiplicity `D.mult a.val`
and trace-class single-copy operators. For each choice of symmetries
`D.Realizes` gives an irreducible realization of the chosen copy on the
symmetric tests. The sum of the single-copy characters times the
multiplicities converges unconditionally to the form on each test.
For matching level tests $f,g$ this gives
$$
\sum_a m_a\,\mathrm{tr}\,\pi_a(f)
=\sum_{e\in B.\mathrm{active}(S)} B.\mathrm{iota}(e)\,
    (B.\mathrm{contribution}\ P\ q\ C'\ \psi\ e)(g_e).
$$
The left side uses `includeLevel f` and the full isotypic multiplicities.
There is no division by the number of global orbits here. This is a
`HasSum` assertion. Local finiteness, factorization on product tests,
the auxiliary character prescription, and realization on the full local
orthogonal group require additional arguments.
