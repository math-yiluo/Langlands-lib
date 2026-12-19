# Statement: cycle matching for composite twisted endoscopic data with tempered parameters

Module `Langlands.Endoscopy.Tempered.CompositeTemperedCycleMatchStatement`. It defines the
proposition
`CompositeTemperedCycleMatchStatement.{u, v, w, i, g, r, o, a, a₀, e, l, b, c, d, k, t}` and
proves nothing; the module `Langlands.Endoscopy.Tempered.CompositeTemperedCycleMatchProof`
proves it as `compositeTemperedCycleMatch`.

## Mathematical origin

Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*
(AMS Colloquium Publications 61, 2013), Theorem 2.2.1(a) (p. 65), is the twisted endoscopic
character identity for `GL_N` and a twisted endoscopic datum in the set `Ẽ(N)`, which contains
the composite data `G = G₊ × G₋`. For a composite datum whose bounded parameter
`φ = φ₊ × φ₋` is not discrete, Arthur §6.6, p. 354, reduces the identity by descent to a
proper Levi subgroup through which `φ` factors as a discrete parameter. The twisted character
is taken for the Whittaker-normalized extension of the representation of `GL_N` (Arthur §2.2,
pp. 63–64), and that normalization is compatible with parabolic induction (p. 64).

This module states the assembly of the following statements of the Library for a composite
datum `Q` with tempered parameters:

- `Langlands.Endoscopy.Tempered.CompositeBlockStatement`, applied to the composite datum `Q₀`
  of the middle block of the Levi (discrete parameters `φ₊,₀ × φ₋,₀`), gives the
  Whittaker-normalized extension `A₀` of the middle representation and the exactness of
  `CompositeMatch Q₀ α₀` for it;
- `Langlands.Endoscopy.Tempered.CompositeTemperedBlockStatement` descends from the middle block
  to `GL_n(E)`: the relation `CompositeMatch Q α` is exact for the extension `A` of `π`, and
  total when every test on the twisted GL coset matches some finite sum of tensors for `Q`;
- `Langlands.Endoscopy.Tempered.CycleExtensionStatement` turns the two single-factor
  properties into the corresponding properties of `CycleMatch μ m (CompositeMatch Q α)` on the
  cycle of `m + 1` copies of `π`.

The middle datum enters through its local product identity
`Q₀.ProductIdentity`, defined in `Langlands.Endoscopy.Tempered.CompositeCycleMatchStatement`
(the local output of a global comparison, Arthur Lemma 6.6.3, pp. 357–358, for discrete
composite parameters). Cancelling the other local factors gives `Q₀.Identity`. The module is
the tempered analogue of `CompositeCycleMatchStatement`, which treats one composite datum
with discrete parameters.

## The statement

The proposition is an implication. Its first three premises are the propositions
`CompositeBlockStatement.{u, v, w, i, g, r, o, a₀, e, l, c, d}`,
`CompositeTemperedBlockStatement.{u, v, w, i, g, r, o, a, a₀, e, l, b, c, k}` and
`CycleExtensionStatement.{e, b}`. It then quantifies over:

- a packet table `B` over a coefficient datum `K`, keys `yp`, `ym`, `yp₀`, `ym₀`, a composite
  datum `Q : CompositeData B yp ym` (the datum with tempered parameters) and a composite datum
  `Q₀ : CompositeData B yp₀ ym₀` (the middle datum with discrete parameters);
- fields `F` and `E` with `E` an `F`-algebra, a Hausdorff topological ring structure on `E`, an
  `F`-automorphism `σ` of `E` with `σ * σ = 1`, and the pinned twists `glTwist σ n hσ` and
  `glTwist σ (d none) hσ`;
- a finite type `κ` with decidable equality (the exchanged pairs), a degree `n` and degrees
  `d : Option κ → ℕ`, with second-countable, locally compact, totally disconnected topologies
  and Borel σ-algebras on `GL_n(E)` and every `GL_{d i}(E)` as instance arguments;
- Haar measures `μ` on `GL_n(E)` and `ν i` on `GL_{d i}(E)`, and isomorphisms of topological
  groups `α : GL_n(E) ≃ Q.glGroup.X` and `α₀ : GL_{d none}(E) ≃ Q₀.glGroup.X`;
- admissible representations `ρ i` of `GL_{d i}(E)` on `U i` (`ρ none` the middle block,
  `ρ (some j)` the block of the pair `j`) and an isomorphism `eρ` of `ρ none` with the
  representation of `Q₀` transported along `α₀`;
- a representation `I` of `GL_{d none}(E)` on `Y` with a surjective intertwining map
  `q : I → ρ none`, a subgroup `N₀` with a character `χ₀`, a Whittaker functional `Ω` of `I`
  and a Whittaker-normalized twist operator `T` on `I` (`WhittakerTwist`);
- an admissible representation `π` of `GL_n(E)` on `V`, a subgroup `N` of `GL_n(E)` with a
  character `χ`, and a map `ct` from test functions on `GL_n(E)` to test functions on
  `∀ i, GL_{d i}(E)`;
- a length `m` and the automorphism `η` of `(Fin (m + 1) → GL_n(E))` that rotates the factors
  and applies `glTwist σ n hσ` to the last one.

It assumes:

1. (middle product identity) `Q₀.ProductIdentity`;
2. (transfer for `Q`) every test on `Q.glGroup.X` matches some finite sum of tensors for `Q`;
3. (middle chart) `(ν none).map α₀ = Q₀.glGroup.haar` and
   `α₀ (glTwist σ (d none) hσ h) = Q₀.twist (α₀ h)` for every `h`;
4. (middle Whittaker data) every `(N₀, χ₀)`-Whittaker functional of `I` is a multiple of `Ω`,
   and `Q₀.extension (eρ (q y)) = eρ (q (T.op y))` for every `y`;
5. (twisted induction) for every extension `A₀` of `ρ none` for `glTwist σ (d none) hσ` with
   `A₀ (q y) = q (T.op y)` for every `y` and fixing every `(N₀, χ₀)`-Whittaker functional of
   `ρ none`, there is an extension `A` of `π` for `glTwist σ n hσ` that fixes every
   `(N, χ)`-Whittaker functional of `π` and satisfies, for every test `f`,
   `twistedDistribution μ π ha A f` equal to the twisted distribution, for the product measure
   `Measure.pi ν`, of `FiniteTensor.external ρ` with the endomorphism
   `PiTensorProduct.map (Function.update 1 none A₀)` at `ct f` (that is, `A₀` on the middle
   block and the identity on the pair blocks);
6. (Levi transfer) hypothesis 4 of `CompositeTemperedBlockStatement`: if the transport
   `Hecke.TestFunction.pullback α.symm.toHomeomorph f` matches `∑ k, hp k ⊗ hm k` for `Q`, then
   `ct f = ∑ l, SchwartzBruhat.piTensor (a l)` for finitely many families of tests `a l` and
   numbers `z l` with `CompositeMatch Q₀ α₀ (a l none) (z l)` and
   `Q.value hp hm = ∑ l, z l * ∏ j, Character.distribution (ν (some j)) (ρ (some j)) (hρ (some j)) (a l (some j))`;
7. (cycle) `η g j` is `glTwist σ n hσ (g (finRotate (m + 1) j))` for `j = Fin.last m` and
   `g (finRotate (m + 1) j)` otherwise.

It concludes `Q₀.Identity` and the existence of an extension `A` of `π` for `glTwist σ n hσ`
such that:

- `A` fixes every `(N, χ)`-Whittaker functional of `π`;
- every test `f` on `GL_n(E)` has some `z` with `CompositeMatch Q α f z`;
- `CompositeMatch Q α f z` implies `twistedDistribution μ π ha A f = z`;
- there is an extension `A'` of the external tensor product `τ` of `m + 1` copies of `π` for
  `η` that sends `⨂ v j` to the rotated tensor with `A` applied in the last slot, on which every
  test has a value for `CycleMatch μ m (CompositeMatch Q α)`, and
  `CycleMatch μ m (CompositeMatch Q α) f z` implies that the twisted distribution of `τ` with
  `A'` for the product of `m + 1` copies of `μ` takes the value `z` at `f`.

## The hypotheses in the intended instance

`π` is an irreducible tempered representation of `GL_n(E)` fixed by the twist, with parameter
the image of `φ₊ × φ₋`, so that `π ≅ I_P(σ)` for the standard parabolic `P` of a palindromic
Levi `GL_{n_1} × ⋯ × GL_{n_r} × GL_{n_0} × GL_{n_r} × ⋯ × GL_{n_1}` and
`σ = σ_1 ⊗ ⋯ ⊗ σ_r ⊗ π_0 ⊗ σ_r^θ ⊗ ⋯ ⊗ σ_1^θ`. Then `κ = {1, …, r}`, `d none = n_0`,
`d (some j) = n_j`, `ρ none = π_0`, `ρ (some j) = σ_j`, and `(I, q, T)` is the standard module
of `π_0` with its Whittaker-normalized twist operator (for the discrete `π_0`, `I = π_0` and
`q` the identity). The map `ct` is the twisted constant term along the `θ`-stable parabolic,
followed on each exchanged pair by the convolution that turns the trace of the swap on
`σ_j ⊗ σ_j^θ` into the ordinary trace of `σ_j`, as in `CompositeTemperedBlockStatement`.

Hypothesis 5 packages two standard results on general linear groups:

- the extension of `I_P(σ)` induced from the Whittaker-normalized extension of `π_0` and the
  swaps on the pairs is the Whittaker-normalized extension of `π` (Arthur §2.2, p. 64);
- the twisted descent formula: the twisted character of `π` with this extension, for the
  measure `μ`, is the twisted character of the Levi at the twisted constant term `ct f`, for
  the product measure `Measure.pi ν` (the twisted form of van Dijk's formula).

The statement takes both as hypotheses, and this module does not prove them. In the
endomorphism `PiTensorProduct.map (Function.update 1 none A₀)` of hypothesis 5, the middle
factor `ρ none` carries `A₀` and each exchanged-pair factor `ρ (some j)` carries the identity
operator `1`, so on the pair blocks the twisted distribution is the ordinary character of
`GL_{n_j}(E)`. Since `q` is surjective, the condition `A₀ (q y) = q (T.op y)` determines `A₀`,
so hypothesis 5 concerns one extension of `ρ none`.
Hypothesis 6 is the transfer input of the descent, explained in
`CompositeTemperedBlockStatement.md`. Hypotheses 1 and 2 are the local output of the global
comparison for `Q₀` and the existence of transfer for `Q`.

The family `ρ` is indexed by `Option κ` with the middle representation as `ρ none`, and all
its spaces `U i` lie in one universe `Type c`. A representation `π_0` of `GL_{d none}(E)` on
`V₀ : Type c` and representations `σ_j` of `GL_{d (some j)}(E)` on `Y j : Type c` give such a
family by `Option.rec`: `U i` is `V₀` at `none` and `Y j` at `some j`, and `ρ i` is `π_0` at
`none` and `σ_j` at `some j`. This module does not contain that construction.
