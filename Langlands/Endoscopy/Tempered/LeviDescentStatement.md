# Statement: descent of a twisted endoscopic character identity to a twisted Levi

Module `Langlands.Endoscopy.Tempered.LeviDescentStatement`. It defines the relation
`CombinationMatch` and the proposition `LeviDescentStatement.{u, v, uI, uH, uW, w}`, and
proves nothing; the module `Langlands.Endoscopy.Tempered.LeviDescentProof` proves the
proposition as `leviDescent`.

## Mathematical origin

Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*
(AMS Colloquium Publications 61, 2013), §6.6, p. 354: for a twisted endoscopic datum `G` in
the larger set `Ẽ(N)` (simple or composite) and a bounded parameter `φ` of `G` that is not
discrete, `φ` is the image of a discrete parameter `φ_M` of a proper Levi subgroup `M` of `G`,
and "the usual argument of descent on any such `G` reduces the statement [Theorem 2.2.1(a)]
to a corresponding assertion for `M`". This module isolates that argument, for the
nonarchimedean twisted general linear group, as a statement about the twisted trace
distributions of the Library (`Langlands.BaseChange.twistedDistribution`): the three
analytic inputs of the descent are hypotheses, and the conclusion is the bookkeeping that
turns them into the matching relation consumed by
`Langlands.Endoscopy.Tempered.CycleExtensionStatement` (its hypotheses
`∀ f, ∃ z, Match f z` and `∀ f z, Match f z → twistedDistribution μ ρ hρ T f = z`).

In the intended instance, `G = GL_N(E)` with its pinned twist, `π` is an irreducible tempered
representation fixed by the twist, so `π ≅ I_P(σ)` for the standard parabolic `P` of a
palindromic Levi `GL_{n_1} × ⋯ × GL_{n_r} × GL_{n_0} × GL_{n_r} × ⋯ × GL_{n_1}` and
`σ = σ_1 ⊗ ⋯ ⊗ σ_r ⊗ π_0 ⊗ σ_r^θ ⊗ ⋯ ⊗ σ_1^θ`, and `A` is the Whittaker-normalized
extension (Arthur §2.2, p. 63). The factors `H i` are `GL_{n_0}(E)` (the middle block,
with `B` its Whittaker-normalized extension) and the `GL_{n_j}(E)` (one for each exchanged
pair, with `B = 1`). The map `ct` is the twisted constant term along the `θ`-stable parabolic,
followed on each exchanged pair by the convolution that turns the trace of the swap on
`σ_j ⊗ σ_j^θ` into the ordinary trace of `σ_j`.

## Definitions

`CombinationMatch Tr S f z`, for a relation `Tr` between test functions on `G` and elements of
a type `Y` (endoscopic tests) and a value map `S : Y → ℂ`: there are `n`, coefficients `c k`,
tests `φ k` on `G` and elements `h k` of `Y` with `Tr (φ k) (h k)` for every `k`,
`f = ∑ k, c k • φ k` and `∑ k, c k * S (h k) = z`. With `Tr` the transfer relation of a twisted
endoscopic datum and `S` a stable linear form, this is the relation "the stable value of a
transfer of `f` is `z`", extended to finite linear combinations.

## The statement

The statement quantifies over:

- a second-countable, Hausdorff, locally compact, totally disconnected topological group `G`
  with its Borel σ-algebra and a Haar measure `μ`; an admissible representation `π` of `G`
  on `V` and an endomorphism `A` of `V`;
- a finite index type `ι` with decidable equality and groups `H i` of the same kind as `G`,
  with Borel σ-algebras and Haar measures `ν i`; admissible representations `ρ i` of `H i`
  on `W i`, endomorphisms `B i` of `W i`, and arbitrary relations
  `Match i : SchwartzBruhat (H i) → ℂ → Prop`;
- a map `ct` from test functions on `G` to test functions on the product group `∀ i, H i`;
- a type `Y`, a relation `Tr : SchwartzBruhat G → Y → Prop` and a map `S : Y → ℂ`.

It assumes:

1. (twisted induction) for every test `f`, `twistedDistribution μ π hπ A f` equals the
   twisted distribution, for the product measure `Measure.pi ν`, of the external tensor
   product `FiniteTensor.external ρ` with the endomorphism `PiTensorProduct.map B`, at
   `ct f`;
2. (Levi transfer) whenever `Tr f h`, there are `n`, tests `a l i` on `H i` and numbers
   `z l i` (for `l : Fin n`, `i : ι`) with `ct f = ∑ l, SchwartzBruhat.piTensor (a l)`,
   `Match i (a l i) (z l i)` for all `l, i`, and `S h = ∑ l, ∏ i, z l i`;
3. (factor identities) for every `i`, `Match i b z` implies
   `twistedDistribution (ν i) (ρ i) (hρ i) (B i) b = z`.

It concludes:

- `Tr f h` implies `twistedDistribution μ π hπ A f = S h`;
- `CombinationMatch Tr S f z` implies `twistedDistribution μ π hπ A f = z`;
- if every test `f` has some `h` with `Tr f h`, then every `f` has some `z` with
  `CombinationMatch Tr S f z`.

## The hypotheses in the intended instance

Hypothesis 1 is the twisted form of van Dijk's formula for the induced extension
(van Dijk, *Computation of certain induced characters of p-adic groups*, Math. Ann. 199
(1972)), combined with two facts: the Whittaker-normalized extension of `I_P(σ)` is the
operator induced from the Whittaker-normalized extension of `σ` (Arthur §2.2, p. 64, by
the structure of induced Whittaker models of Shalika and Casselman–Shalika), and on an
exchanged pair the trace of the swap is the ordinary trace of a convolution. The Library
module `Langlands.BaseChange.TwistedVanDijkStatement` states the base-change instance of the
twisted formula (Henniart–Lemaire, Mém. SMF 124 (2011), II.4.5); that module does not cover
the twist of a palindromic Levi used here, so the formula enters this statement as a
hypothesis.

Hypothesis 2 combines three standard properties of twisted transfer and stable
distributions: transfer commutes with constant terms (a transfer `h` of `f` has constant term
`h_{M'}` along the Levi `M' = GL_{n_1} × ⋯ × GL_{n_r} × G'_0` that is a transfer of the
twisted constant term of `f`); the stable linear form of a nondiscrete parameter is induced,
`S_{φ'}(h) = S_{φ'_{M'}}(h_{M'})`; and on `M'` the transfer is the identity on the general
linear factors (up to the character twists of the embedding in the unitary case) and the
transfer of `G'_0` on the middle factor, while `S_{φ'_{M'}}` is the product of the ordinary
characters of the `σ_j` and the stable form of the middle parameter. The relation
`Match i` is then the ordinary character on the general linear factors and the matching
relation of the middle datum on the middle factor.

Hypothesis 3 is, on a general linear factor with `B i = 1`, the definition of the ordinary
character (`twistedDistribution_one`), and on the middle factor the twisted endoscopic
character identity of lower degree.

The statement uses no general linear structure: it holds for any such groups, and the
instance above is how it is meant to be applied.
