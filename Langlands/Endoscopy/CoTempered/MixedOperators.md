# The two sides of the diagonal transition and the GL row of a key

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504, proof of Proposition 4.5.2 (pp. 94–96) and Corollary 4.5.3.

## Setting

In the proof of Proposition 4.5.2 the parameter is written `ψ = ψ' ⊕ ψ₀` with
`ψ₀ = φ₀ ⊠ S₂`. On the Aubert side there is an exact sequence of representations
of `GL_N(E)`

`0 → π_{ψ̂'} × π_{ψ₀^A} → π_{ψ̂'} × Î_{ψ₀} → π_{ψ̂'} × π_{ψ̂₀} → 0`,

the image under Aubert duality of the sequence built from the length-two standard
module `I_{ψ₀}`. The module `MixedTransition` records such a sequence as
`MixedTransition.Extension` and the comparison of two actions of the twist `θ` on
its middle term as `MixedTransition.Comparison`.

The comparison has two independent sources.

* The **signed side**: the action `θ̂_W` obtained by transporting, along Aubert
  duality, the action of `θ` that fixes a Whittaker functional on the standard
  module. It is twisted by `θ`, acts on the diagonal submodule as `r` times
  Arthur's action `S`, and induces `β` times Arthur's action `A` on the quotient
  (the display before "We realize this action" on p. 95).
* The **induction side**: the normalized intertwining operator
  `R̃_P(θ ∘ w, π̃_{ψ̂'} ⊠ π̃_{ψ̂₀})`, continued to the family
  `π_{ψ̂'}|·|^{s'} × Î_{ψ₀}|·|^{s}`. Its value at `0` realizes Arthur's action on
  the quotient, it is holomorphic at `0`, and it restricts on the diagonal
  submodule to the normalized operator of `π_{ψ̂'} × π_{ψ₀^A}` up to the quotient
  of gamma factors (p. 96).

## Declarations

The structure `MixedOperators.Signed E θ r β S A` of the signed side is declared in
`Langlands.Endoscopy.CoTempered.MixedSigned`, which this module imports: an
endomorphism `signed` of the middle term with `signed (g x) = θ(g) (signed x)`, the
twisting of `S`, `signed (j x) = r • j (S x)` and `q (signed x) = β • A (q x)`.

* `MixedOperators.Normalized E θ a b S A` holds the induction side: families
  `middle` and `diagonal` of endomorphisms, weakly holomorphic at `0`
  (`MixedTransition.Regular`), with `middle 0` twisted by `θ`, inducing `A` on the
  quotient, `diagonal 0 = S`, and
  `a z • middle z (j x) = b z • j (diagonal z x)` for `z` near `0`, `z ≠ 0`.
* `MixedOperators.assemble` combines a `Signed` and a `Normalized` into
  `MixedTransition.Comparison E θ r β a b`; the fields are taken over unchanged.
* `MixedOperators.Row σ hσ V op R` says that a smooth representation `V` of
  `GL_N(E)` (`MixedSign.Space`) with a linear automorphism `op` is the GL row `R`
  (a `PacketTable.PrincipalData`) of a packet key: a topological group isomorphism
  `group` from `GL_N(E)` onto the row's group carrying `glTwist σ N hσ` to the row
  twist, and a linear isomorphism `model` from `V` onto the row's model carrying
  the action of `g` to the action of `group g` and `op` to the row's extension.
* `MixedOperators.Parameter X base x` says that the A-parameter of the packet key
  `x` is the direct sum of the family `X` of A-parameters of `W_E`: a topological
  isomorphism `move` of the key's Weil group onto `W_E` lying over
  `base : V ≃ₜ* W_F` (through `ground`), and a representative `rep` of `x.ψ` whose
  trace at `((w, b), c)` is `∑ j, tr X_j((move w, b), c)`. Since the
  representations are semisimple, this determines the class of `x.ψ`.
* `MixedOperators.Shape A` says that the block `A` has the form `φ₀ ⊠ S₂` of
  Proposition 4.5.2: a tempered A-parameter `base` of positive dimension `e`
  (trivial on the Arthur `SL₂`), irreducible (its only invariant subspaces of
  `ℂ^e` are `⊥` and `⊤`), with `tr A((w, b), c) = tr base((w, b), c) · tr S₂(c)`,
  where `S₂` is `Index.planeRep (weilSubgroup F E) true`, the standard
  representation of the Arthur factor.

### Representations of `GL_N(E)` attached to a family

The GL side of the proof concerns the representations `π_ψ` of `GL_N(E)` attached
to an A-parameter `ψ = ⊕ Y_j`, with Arthur's action `θ_A` of the twist (AGIKMS
§1.4, Arthur's extension, normalized by a Whittaker functional on the standard module).

* `MixedOperators.standardModule S π s` is the normalized induction
  `NormalizedIntertwining.induced (fieldData F E) S π s` of the blocks `π` of shape
  `S`, block `i` twisted by `|det|^{s_i}` with real `s_i`.
* `MixedOperators.ArthurNormalized σ hσ ψW rep action` says that `action` is Arthur's
  normalization on `rep`: there are irreducible tempered blocks with strictly
  decreasing real exponents, a projection `proj` of their standard module onto `rep`
  satisfying `TwistedGL.IsStandardProjection` (nonzero, surjective, onto the
  irreducible head, spanning the intertwiners to `rep`), a Whittaker functional on the
  standard module for the generic character `Whittaker.entrywiseCharacter ψW.complex N`
  of the upper unipotent subgroup, and an operator `op : WhittakerTwist (glTwist σ N hσ)`
  (twisted by the pinned twist and fixing the nonzero functional) with
  `action (proj f) = proj (op.op f)`. This is the Langlands quotient description of
  the normalization.
* `MixedOperators.HasParameter c Y rep pos` ties `rep` to the family `Y` through the
  local Langlands correspondence of `GL_N(E)`: an L-parameter `φ` of the Weil group of
  `E` (as a `p`-adic field, `E.asPadicField`) whose trace at `(w, b)` is
  `∑ j, tr (associatedArtinRep (Y j)) (standaloneWeilEquiv F E w, b)`, i.e. the
  L-parameter associated with `⊕ Y_j`, and an irreducible admissible representation
  `A` (`Correspondence.AutomorphicObject`) with
  `GLNormalization.onLClasses _ (GLNormalization.artinMap _ c) _ (lClassOf φ)` equal to
  its class and with an equivalence from `A` to `rep`.
* `MixedOperators.ArthurRow σ hσ ψW c Y` bundles a representation `rep` of
  `GL_N(E)`, `N = ∑ j, d_j > 0`, irreducible and of finite length, with an operator
  `action` intertwining `glTwist σ N hσ`, such that `HasParameter c Y rep` and
  `ArthurNormalized σ hσ ψW rep action` hold.
* `MixedOperators.sourceComplex σ hσ hc rep finite action twists` is the actual Aubert
  complex of `(rep, action)`, the `TwistedAubert.GLComplex` given by
  `TwistedAubert.GLComplex.pinned` for the continuous twist `σ`.
* `MixedOperators.TerminalSign Z tgt A β` says that the complex `Z` has the terminal
  sign `β` on `(tgt, A)`: for a shape `B` with `Z.Supported B`, an intertwining map
  `t` from the terminal object `Z.last (B.length - 1)` to `tgt` such that
  `t ∘ Z.projection (B.length - 1)` detects `β` against `A`
  (`TraceDiagram.Detects`: some vector `v` with nonzero image satisfies
  `t (op v) = (-1)^{B.length - 1} β · A (t v)`). This is the display
  `D(π_ψ ⊠ θ_A) = β(ψ) π_ψ̂ ⊠ θ_A` on p. 95 read on the top degree of the complex.

## The statement

`MixedOperatorsGLStatement` is the inductive step of the proof of Proposition 4.5.2
on `GL_N(E)`, and gives Corollary 4.5.3 when applied to the family without its last
block. Its hypotheses are:

* the quadratic lift data (`lift`, with `E = F` when there is no lift), the additive
  character `ψ` with self-dual measure `μ` (fixing the gamma factors in
  `MixedSign.normalizer`), and the parity condition of every block, as in
  `MixedSignStatement`;
* the family `X = (X_j)_{j < n}` with blocks of positive dimension, the block `X_k`
  of the shape `φ₀ ⊠ S₂` (`MixedOperators.Shape`) and every other block tempered;
* an involution `σ` of `E` over `F`, continuous, trivial exactly when there is no lift;
* a nontrivial additive character `ψW` of `E` with `ψW ∘ σ = ψW`, for Arthur's
  normalization;
* a full correspondence `c` for `GL` over `E` (`Correspondence.IsFullCorrespondence`);
* `src : ArthurRow σ hσ ψW c X`, the representation `π_ψ` with `θ_A`, and
  `tgt : ArthurRow σ hσ ψW c (swapRep ∘ X)`, the representation `π_ψ̂` with `θ_A`;
* `TerminalSign (sourceComplex … src …) tgt.rep tgt.action β`.

Its conclusion: there is `MixedSign.Operators lift ψ μ X k β` (carrier universe
`max u l`) with twist `σ` and a linear isomorphism `e` from its quotient onto
`tgt.rep`, equivariant for `GL_N(E)`, carrying the action `A` of its comparison to
`tgt.action`. In the source the quotient scalar `β = β(ψ)` is then identified with the
packet sign by Lemma 4.4.4, part (1) for the whole family and part (2) for the
positive factor; this file does not contain that identification.

This file defines the structures and states `MixedOperatorsGLStatement`; it does not
prove the statement.
