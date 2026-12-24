# The terminal sign of the single mixed block on `GL_N(E)`

This module states Proposition 4.5.1 of Atobe, Gan, Ichino, Kaletha, Mínguez, Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3, §4.5, printed p. 94), cited below as AGIKMS, for the irreducible
parameter `ψ₀ = φ₀ ⊠ S₂` of the single mixed block, and the reduction of
`MixedHatTraceStatement` (module `Langlands.Endoscopy.CoTempered.MixedHatTrace`) to it.
It defines two statements and proves neither of them.

## The source

For a conjugate-self-dual A-parameter `ψ` of `GL_N(E)` let `π_ψ` be the associated
irreducible representation and `π̃_ψ = π_ψ ⊠ θ_A` its extension to
`GL_N(E) ⋊ ⟨θ⟩` by Arthur's action `θ_A`. AGIKMS (§4.1, printed pp. 79–80) define the
Aubert dual of a representation of `GL_N(E) ⋊ ⟨θ⟩` by a functor (their Definition B.4.1).
The Aubert dual of `π̃_ψ` is `π_{ψ̂} ⊠ θ̂_A`, where `ψ̂` interchanges the two copies of
`SL₂(ℂ)` and `θ̂_A = ±θ_A`. Their Proposition 4.1.1 (3) compares the functor with the
alternating sum `D` of the inductions of the Jacquet modules along the `θ`-stable standard
parabolic subgroups: `D(π̃) =_θ (-1)^m π̃^∧` for irreducible `π̃`, where
`m = dim(A_{M₀}/A_{GL_N(E)})` for a minimal standard parabolic subgroup `P₀ = M₀N₀` with
nonzero Jacquet module, and `=_θ` is equality of twisted characters. The sign
`β(ψ) ∈ {±1}` is defined on p. 80 by `D(π̃_ψ) =_θ β(ψ) π̃_{ψ̂}`. So the action given by
the functor is `θ̂_A = (-1)^m β(ψ) θ_A`, and `β(ψ) θ_A` is the Euler-adjusted action
`(-1)^m θ̂_A`. AGIKMS Proposition 4.5.1 reads: *assume Hypothesis 4.4.2; if `ψ` is
irreducible and conjugate-self-dual, then `β(ψ) = (-1)^{r(ψ)}`.* Hypothesis 4.4.2 asks
for Arthur's endoscopic character relations for the classical groups involved. The proof
twists `ψ` into the parameters of a classical group `G` (Lemma 4.1.2), uses `A_ψ = {1}`
to reduce to `β(π)` for one member `π` of the packet (Lemma 4.4.4 (1)), takes `π` in the
associated L-packet (Arthur, Proposition 7.4.1, and Mok, Proposition 8.4.1, which need
Hypothesis 4.4.2), and reads off the sign from an embedding of `π` into an induced
representation with `[ab/2]` factors for `ψ = ρ ⊠ S_a ⊠ S_b` (Theorem C.4.3), where
`r(ψ) = [ab/2]`.

The proof of AGIKMS Proposition 4.5.2 (printed pp. 94–96) applies Proposition 4.5.1 to
`ψ₀ = φ₀ ⊠ S₂`, with `φ₀` an irreducible tempered representation of `W_E × SL₂(ℂ)`;
`ψ₀` is irreducible. This is the case stated here.

## `MixedIrreducibleSignStatement`

The binders are those of `MixedSignedSingleStatement` (module
`Langlands.Endoscopy.CoTempered.MixedSignedStatement`) that concern the row of `ψ₀` and
the row of `ψ̂₀`:

- a `p`-adic field `F` with an extension `E` and an optional quadratic lift `lift`, with
  `lift = none → E = baseExtension F`;
- a family `X` over `Fin 1` of nonarchimedean A-representations of `W_E` of common parity
  `ε`, positive dimensions `d j`, whose block `X k` has the shape
  `MixedOperators.Shape (X k)`: `X k = φ₀ ⊠ S₂` with `φ₀` irreducible and tempered. Over
  `Fin 1` the family is the single parameter `ψ₀`, and parity makes it conjugate-self-dual
  (self-dual when `E = F`);
- the pinned twist `σ`, an automorphism of `E` over `F` with `σ * σ = 1`, continuous for
  the topology of `fieldData F E`, with `σ = 1 ↔ lift = none`; an additive character
  `ψW` fixed by `σ`; and a full correspondence `c`
  (`Correspondence.IsFullCorrespondence`);
- an Arthur row `src : MixedOperators.ArthurRow σ hσ ψW c X` and an Arthur row
  `tgt : MixedOperators.ArthurRow σ hσ ψW c (fun j => swapRep (X j))`. An Arthur row is an
  irreducible representation of `GL_N(E)`, `N = ∑ j, d j`, whose L-parameter under `c` is
  the sum of the associated L-parameters of the family, with an operator intertwining the
  twist by `σ` in Arthur's normalization for `ψW`. So `src` is `π_{ψ₀} ⊠ θ_A` and `tgt` is
  `π_{ψ̂₀} ⊠ θ_A`.

The conclusion is

`MixedOperators.TerminalSign (MixedOperators.sourceComplex σ hσ hc src.rep src.finite
  src.action src.twists) tgt.rep tgt.action (MixedCross.sign lift X)`.

Here `Z = MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists`
is the actual twisted Aubert complex of `src` with the pinned twist; `Z.traceDiagram`
carries on each degree `i` an operator `L_i = Z.traceDiagram.op i` intertwining the twist.
`TerminalSign Z tgt.rep tgt.action β` asks for a block shape `B` of `N` with
`Z.Supported B` (the representation is a subquotient of a representation induced from a
finite-length quasicuspidal representation of the standard Levi subgroup `M_B` of shape
`B`) and an intertwining map `t` from the terminal object `Z.last m` of degree
`m = B.length - 1` to `tgt.rep` such that, for `q = t ∘ Z.projection m`,
`Z.traceDiagram.Detects m q tgt.action β` holds: some vector `v` of degree `m` has
`q v ≠ 0` and

`q (L_m v) = ((-1)^m * β) • tgt.action (q v)`.

Since `M_B` is a product of `B.length` general linear groups,
`m = dim(A_{M_B}/A_{GL_N(E)})` is the exponent of AGIKMS Proposition 4.1.1 (3). The
operator induced by `L_m` on the terminal quotient plays the role of the action `θ̂_A`
given by the functor, and the condition says that it is `(-1)^m β` times `θ_A` on a
nonzero vector, the relation `θ̂_A = (-1)^m β(ψ) θ_A` above. Equivalently the
Euler-adjusted operator `(-1)^m L_m` induces `β θ_A`, which is the definition
`D(π̃_ψ) =_θ β(ψ) π̃_{ψ̂}` of `β`. When the target is irreducible,
`TraceDiagram.op_signed` (module `Langlands.Endoscopy.TwistedAubert.TerminalSign`)
extends the equation to every vector, and `TraceDiagram.alternating_signed` identifies the
alternating twisted trace of the complex with `β` times the twisted distribution of
`tgt.action`. The same form is used by `MixedTemperedSignStatement` (module
`Langlands.Endoscopy.CoTempered.MixedTemperedSignStatement`), which states the tempered
case, AGIKMS Proposition 4.1.3. The scalar `MixedCross.sign lift X` is `-1` to the number
of pairs, under conjugate duality (ordinary duality when `lift = none`), in the combined
multiset of infinitesimal Weil classes of the `X j`; for `ψ₀ = ρ ⊠ S_a ⊠ S₂` this is
`(-1)^{r(ψ₀)}`. The statement asserts the sign for every choice of the two rows.

The statement does not assume Hypothesis 4.4.2: it records the conclusion of
Proposition 4.5.1 as a proposition, and a proof of it has to supply that input.

## `MixedHatTraceReductionStatement`

`MixedHatTraceReductionStatement` is the implication

`MixedSignedSingleStatement → ArthurRowStatement → MixedIrreducibleSignStatement →
  MixedHatTraceStatement`,

at the same universe levels, with `ArthurRowStatement` from the module
`Langlands.Endoscopy.CoTempered.MixedRows`. It records how the twisted character identity
on `Î₀` follows in AGIKMS:

- `ArthurRowStatement` gives an Arthur row `src` of `X`, from the parity of each member
  and the positivity of `N`;
- `MixedIrreducibleSignStatement` gives the terminal sign `β = MixedCross.sign lift X` for
  `src` and `tgt`;
- `MixedSignedSingleStatement`, applied with this `β` and with an additive character and
  a self-dual Haar measure on `E`, gives an exact sequence `sub.rep → Î₀ → tgt.rep` and an
  operator on `Î₀` intertwining the pinned twist, acting on the subrepresentation as
  `MixedCross.sign lift X • sub.action` and on the quotient as `β • tgt.action`.

Since `MixedCross.sign lift X` squares to `1`, multiplying that operator by it gives an
operator on `Î₀` restricting to `sub.action` and inducing `tgt.action`, and additivity of
twisted distributions on short exact sequences gives the identity of
`MixedOperators.TwistedTraceSum`. In AGIKMS this is the step on printed p. 96 where
Proposition 4.5.1 enters, through `β(ψ₀) = (-1)^{r(ψ₀)}`.
