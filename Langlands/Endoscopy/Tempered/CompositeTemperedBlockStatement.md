# Statement: composite twisted endoscopic character identity for tempered parameters

Module `Langlands.Endoscopy.Tempered.CompositeTemperedBlockStatement`. It defines the
proposition `CompositeTemperedBlockStatement.{u, v, w, i, g, r, o, a, a₀, e, l, b, c, k}` and
proves nothing; the module `Langlands.Endoscopy.Tempered.CompositeTemperedBlockProof` proves
it as `compositeTemperedBlock`.

## Mathematical origin

Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*
(AMS Colloquium Publications 61, 2013), Theorem 2.2.1(a) (p. 65), is the twisted endoscopic
character identity for `GL_N` and a twisted endoscopic datum `G` in the larger set `Ẽ(N)`.
That set contains the composite data `G = G₊ × G₋`, for which a bounded parameter is a pair
`φ = φ₊ × φ₋`. When `φ` is not discrete, Arthur §6.6, p. 354, reduces the identity by "the
usual argument of descent" to the corresponding assertion for a proper Levi subgroup, through
which `φ` factors as a discrete parameter. This module states that reduction for a composite
datum of the nonarchimedean twisted general linear group. The middle block of the Levi
carries the composite matching relation `CompositeMatch` of a smaller composite datum with
discrete parameters (module `Langlands.Endoscopy.Tempered.CompositeBlockStatement`). The
conclusion is the same relation for the composite datum with tempered parameters: its
exactness for the extension `A`, and its totality given the existence of transfers. These are
the two single-factor hypotheses of `Langlands.Endoscopy.Tempered.CycleExtensionStatement`
(`∀ f, ∃ z, Match f z` and `∀ f z, Match f z → twistedDistribution μ ρ hρ T f = z`) with
`Match = CompositeMatch Q α`.

The parameters this covers are the tempered `φ₊` and `φ₋` that are not discrete: reducible
parameters whose constituents are of different types (non-self-dual pairs `ρ ⊕ ρ^∨`, or
self-dual constituents of the parity opposite to the group, which occur with even
multiplicity), and self-dual constituents of the right parity with multiplicity at least two.
Each non-self-dual pair, and each pair of equal self-dual constituents beyond a remainder of
multiplicity at most one, goes into the Levi as an exchanged pair of general linear blocks, and
the discrete remainder `φ₊,₀ × φ₋,₀` is a parameter of the smaller composite datum of the middle
block.

The statement is the instance of `Langlands.Endoscopy.Tempered.LeviDescentStatement` with
index type `Option κ`, factors `GL_{d i}(E)`, middle relation `Match none = CompositeMatch Q₀ α₀`,
pair relations "the value is the ordinary character", endoscopic tests the finite sums of
tensors of the datum `Q`, and values `Q.value`. In that instance the relation
`CombinationMatch` of `LeviDescentStatement` becomes `CompositeMatch Q α`, transported along
`α`.

## The statement

The statement quantifies over:

- a packet table `B` over a coefficient datum `K`, keys `yp`, `ym` and a composite datum
  `Q : CompositeData B yp ym` (the datum `G₊ × G₋` with the tempered parameters), and keys
  `yp₀`, `ym₀` and a composite datum `Q₀ : CompositeData B yp₀ ym₀` (the middle datum
  `G₊,₀ × G₋,₀` with the discrete parameters);
- fields `F` and `E` with `E` an `F`-algebra, a Hausdorff topological ring structure on `E`, an
  `F`-automorphism `σ` of `E` with `σ * σ = 1`, and the pinned twist `glTwist σ n hσ`;
- a finite type `κ` with decidable equality (the exchanged pairs), a degree `n` and degrees
  `d : Option κ → ℕ` (`d none` for the middle block, `d (some j)` for the pair `j`), with
  second-countable, locally compact, totally disconnected topologies and Borel σ-algebras on
  `GL_n(E)` and every `GL_{d i}(E)` as instance arguments;
- Haar measures `μ` on `GL_n(E)` and `ν i` on `GL_{d i}(E)`; isomorphisms of topological groups
  `α : GL_n(E) ≃ Q.glGroup.X` and `α₀ : GL_{d none}(E) ≃ Q₀.glGroup.X`;
- an admissible representation `π` of `GL_n(E)` on `V` and an extension `A` of `π` for the
  twist `glTwist σ n hσ` (the operator `T` of `CycleExtensionStatement`);
- admissible representations `ρ i` of `GL_{d i}(E)` on `U i` with endomorphisms `C i`, and a
  map `ct` from test functions on `GL_n(E)` to test functions on `∀ i, GL_{d i}(E)`.

It assumes:

1. (twisted induction) for every test `f`, the twisted trace of `π(f) ∘ A` equals the twisted
   distribution, for the product measure `Measure.pi ν`, of `FiniteTensor.external ρ` with the
   endomorphism `PiTensorProduct.map C`, at `ct f`;
2. (pair blocks) `C (some j) = 1` for every pair `j`;
3. (middle block) `CompositeMatch Q₀ α₀ b z` implies
   `twistedDistribution (ν none) (ρ none) (hρ none) (C none) b = z`;
4. (Levi transfer) if the transport `Hecke.TestFunction.pullback α.symm.toHomeomorph f` of `f`
   matches the sum of tensors `∑ k, hp k ⊗ hm k` for `Q` (`Q.Matches`), then there are `N`,
   tests `a l i` on `GL_{d i}(E)` and numbers `z l` (`l : Fin N`) with
   `ct f = ∑ l, SchwartzBruhat.piTensor (a l)`, `CompositeMatch Q₀ α₀ (a l none) (z l)` for
   every `l`, and
   `Q.value hp hm = ∑ l, z l * ∏ j, Character.distribution (ν (some j)) (ρ (some j)) (hρ (some j)) (a l (some j))`.

It concludes:

- if the transport of `f` matches `∑ k, hp k ⊗ hm k` for `Q`, then
  `twistedDistribution μ π ha A f = Q.value hp hm` (the composite identity at each matching
  pair);
- `CompositeMatch Q α f z` implies `twistedDistribution μ π ha A f = z`;
- if every test on `Q.glGroup.X` matches some finite sum of tensors for `Q`, then every test
  `f` on `GL_n(E)` has some `z` with `CompositeMatch Q α f z`.

## The hypotheses in the intended instance

`π` is an irreducible tempered representation of `GL_n(E)` fixed by the twist, with parameter
the image of `φ₊ × φ₋`, and `A` is its Whittaker-normalized extension (Arthur §2.2, p. 63). Then
`π ≅ I_P(σ)` for the standard parabolic `P` of a palindromic Levi
`GL_{n_1} × ⋯ × GL_{n_r} × GL_{n_0} × GL_{n_r} × ⋯ × GL_{n_1}` and
`σ = σ_1 ⊗ ⋯ ⊗ σ_r ⊗ π_0 ⊗ σ_r^θ ⊗ ⋯ ⊗ σ_1^θ`, so that `n = n_0 + 2 (n_1 + ⋯ + n_r)`. The
pairs are `κ = {1, …, r}`, `d none = n_0`, `d (some j) = n_j`, `ρ none = π_0` with `C none` its
Whittaker-normalized extension, and `ρ (some j) = σ_j`. The map `ct` is the twisted constant
term along the `θ`-stable parabolic, followed on each exchanged pair by the convolution that
turns the trace of the swap on `σ_j ⊗ σ_j^θ` into the ordinary trace of `σ_j`.

Hypotheses 1 and 2 are those of `LeviDescentStatement` in this instance: the twisted form of
van Dijk's formula for the induced extension, the fact that the Whittaker-normalized extension
of `I_P(σ)` is induced from that of `σ` (Arthur §2.2, p. 64), and the trace of the swap on an
exchanged pair.

Hypothesis 3 is the composite identity for the middle block, whose parameters `φ₊,₀` and
`φ₋,₀` are discrete; it is the last conclusion of `CompositeBlockStatement` for the datum
`Q₀` and the Whittaker-normalized extension of `π_0`.

Hypothesis 4 combines the properties of transfer used in the descent. The constant term of a
transfer `h₊ ⊗ h₋` of `f` along the Levi `M' = M₊ × M₋` (with `M₊ × M₋` the product of the
`GL_{n_j}` and of `G₊,₀ × G₋,₀`, each pair block going to the side of the corresponding
constituents) is a transfer of the twisted constant term of `f`. The stable linear form of
`φ₊ × φ₋` is induced from the discrete parameter of `M'`. On `M'` the transfer is the identity
on the general linear factors (up to the character twists of the embedding in the unitary
case, which `ct` includes), and on the middle factor it is the transfer of the composite datum
`Q₀`. The stable form of `M'` is the product of the ordinary characters of the `σ_j` and of
the stable forms of `φ₊,₀` and `φ₋,₀`. Write `ct f` as a finite sum of product tests and choose
a transfer of each middle factor. Then `z l` is the stable value of that transfer, and the
equality of stable values in hypothesis 4 holds because both sides are stable values of
transfers of the same constant term.

The statement uses only this structure of the descent; the identification of the hypotheses
with the theorems above is how it is meant to be applied.
