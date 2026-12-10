# Smooth extension of the invariant integral in split rank at most one

`Langlands.RealReductive.InvariantIntegralExtensionRankOneStatement` is the statement
`InvariantIntegralExtensionStatement` (S14.4 of the design note
`notes/representation/real-reductive-groups-design.md`) with the one added hypothesis
`R.HasSplitRankAtMostOne` on the linear real reductive group `R`: every θ-stable Cartan
subalgebra `𝔥` of `𝔤` satisfies `R.splitRank 𝔥 ≤ 1`, that is
`dim(𝔥 ∩ 𝔭) − dim(𝔞_G) ≤ 1`, where `𝔞_G` is the Lie algebra of the split component.
Nothing else is changed: the hypothesis is inserted after `R.IsConnectedRealPoints`, and the
data, the vanishing hypothesis and the conclusion are those of the general statement. In
particular the general statement implies this one by instantiation.

Let `𝔥` be a θ-stable Cartan subalgebra with Cartan subgroup `H`, `P` a positive system, `ν`
a measure on `H\⁰G` compatible with Haar measures `μ` on `⁰G` and `μH` on `H`, and `f` a
Schwartz function on `⁰G`. Suppose that for every θ-stable Cartan subalgebra `𝔥'` with
`R.splitRank 𝔥 < R.splitRank 𝔥'`, every Haar measure on `H' = R.cartanSubgroup 𝔥'` and every
compatible measure `ν'` on `H'\⁰G`, the orbital integral `cartanOrbitalIntegral 𝔥' ν' h f`
vanishes at every `h ∈ H'` with `R.weylDiscriminant h ≠ 0`. Then there is a function `E` on
the whole ρ-cover `H̃` that is smooth on `H̃` (`IsRhoCoverSmoothOn` on `Set.univ`), agrees
with `F_f = R.invariantIntegral 𝔥 P ν f` at the regular points, has finite weighted
seminorms `sup_{H̃} (1 + σ)^r |∂(u) E|` for every derivative word and every `r ≥ 0`, and has
compact support when `f` has.

Under the added hypothesis the split ranks are `0` and `1`. When `𝔥` has split rank `1` the
vanishing hypothesis is empty; when `𝔥` has split rank `0` it concerns the Cartan subalgebras
of split rank `1`, and the walls to be crossed are those of the noncompact imaginary roots,
whose Cayley transforms have split rank `1`. This is the reason the rank-one form is stated
separately, as in the order of proof of the design note.

Sources: Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.4, (11.36), printed
p. 402, and §XI.6, printed pp. 407–410 (source
`knapp-1986-representation-theory-semisimple-groups`, SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), condition I3, printed p. 580, and
Théorème 3.3.1, printed p. 582 (source `bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`); Shelstad, *Characters
and inner forms of a quasi-split group over R* (1979), p. 40 (source
`shelstad-1979-characters-inner-forms-quasi-split`, SHA-256
`cf0552cd8b075b47165a2fa6b466df9b5b13e1a18ed50a2703485de35f29d26b`). The split-rank bound is
`HasSplitRankAtMostOne` of the module `Langlands.Representation.RealReductive.SplitRankOne`.
