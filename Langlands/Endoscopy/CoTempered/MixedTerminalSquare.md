# The square of a terminal sign between Arthur rows

The module `Langlands.Endoscopy.CoTempered.MixedTerminalSquare` contains one open statement,
`TerminalSquareStatement`, and three corollaries of it that it proves:
`MixedKeyRows.RowPair.β_sq`, `MixedSplitInput.FactorInput.β_sq` and
`MixedAmbientFamily.LocalInputs.keyData_of`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS), §4.1, the
definition of `β(ψ)` between Proposition 4.1.1 and Lemma 4.1.2.

For elements `π̃₁`, `π̃₂` of the Grothendieck group of finite-length representations of
`GL̃_N(E) = GL_N(E) ⋊ ⟨θ⟩`, the paper writes `π̃₁ =_θ π̃₂` if their characters agree on
every test function supported on the twisted coset `GL_N(E) ⋊ θ` (§4.1, before
Proposition 4.1.1). This is weaker than equality in the Grothendieck group: for example,
the induction to `GL̃_N(E)` of an irreducible representation of `GL_N(E)` is `=_θ 0`.
Proposition 4.1.1(3) defines the alternating sum `D(π̃)` of induced Jacquet modules over
the `θ`-stable standard parabolic subgroups. For irreducible `π̃` it gives
`D(π̃) =_θ ± π̂̃`, where `π̂̃` is the twisted Aubert dual and the sign is
`(-1)^dim(A_{M₀}/A_{GL_N(E)})`.

Let `ψ` be a conjugate-self-dual A-parameter of `GL_N(E)`, let `π̃_ψ = π_ψ ⊠ θ_A` be
Arthur's extension of `π_ψ`, and let `ψ̂` be `ψ` with its two `SL₂` factors swapped. The
Aubert dual of `π̃_ψ` is `π_ψ̂ ⊠ θ̂_A`. Since `θ² = 1`, the operator `θ̂_A` equals
`± θ_A` on `π_ψ̂`, and the paper defines `β(ψ) ∈ {±1}` by `D(π̃_ψ) =_θ β(ψ) π̃_ψ̂`. The statement
here is the fact `β(ψ) ∈ {±1}`, that is `β(ψ)² = 1`, for the Library's form of the sign.
§4.5 computes `β(ψ)`, and §7.6 uses this sign in the comparisons of case (c).

## The statement

An Arthur row `MixedOperators.ArthurRow σ hσ ψW c X` on `GL_N(E)`, `N = ∑ j, d j`, is an
irreducible representation `rep` of finite length whose L-parameter is `⊕ X j` under `c`,
with an operator `action` that intertwines `rep` with its twist by the pinned involution
`σ` (`glTwist σ N hσ`) and is in Arthur's normalization for the Whittaker character `ψW`
(`MixedOperators.ArthurNormalized`).

The actual Aubert complex of a row is `MixedOperators.sourceComplex σ hσ hc src.rep
src.finite src.action src.twists`, the pinned twisted Aubert complex of the representation
with its operator. `MixedOperators.TerminalSign Z tgt A β` says that the complex `Z` has the
sign `β` on the target representation `tgt` with operator `A`: there are a block shape `B`
that supports `Z` and an intertwining map `t` from the terminal object of degree
`m = B.length - 1` of `Z` to `tgt` such that `q = t ∘ Z.projection m` detects `β` against
`A` (`TraceDiagram.Detects`). That is, some vector `v` has `q v ≠ 0` and
`q (op_m v) = (-1)^m β • A (q v)`, where `op_m` is the operator of the trace diagram of `Z`
in degree `m`. The factor `(-1)^m` compensates the sign of the degree-`m` term in the
alternating trace.

This is the Library's form of `D(π̃) =_θ β (tgt, A)`, where `D(π̃)` is the alternating sum of
Proposition 4.1.1(3). The Library derives the twisted character identity from such a
comparison: `GLComplex.resolves_comp` and `TraceDiagram.op_signed` extend the comparison from
`v` to every vector of degree `m`. For an admissible target, `TraceDiagram.alternating_signed` then gives that the
alternating twisted trace of `Z` is `β` times the twisted distribution of `(tgt, A)`. This
is an identity of distributions on the twisted coset, not an equality in the Grothendieck
group.

`TerminalSquareStatement` (universe parameters `u l uc`, in this order): for every `p`-adic
field `F`, extension `E`, involution `σ` of `E` over `F` that is continuous, additive
character `ψW`, correspondence `c`, families `X` and `X'` of A-parameters of the Weil group
of `E` with the same degrees `d`, Arthur rows `src` for `X` and `tgt` for `X'`, and
`β : ℂ`: if the actual Aubert complex of `src` has the terminal sign `β` on
`(tgt.rep, tgt.action)`, then `β ^ 2 = 1`.

The statement asks for no relation between `X` and `X'`. In the paper `X'` is the family of
`ψ̂`, but the argument for `β(ψ) = ±1` only uses that both operators square to one.

## The corollaries

- `MixedKeyRows.RowPair.β_sq`: the sign `P.β` of a row pair `P` squares to one. A row pair
  carries Arthur rows `P.src` and `P.tgt` and the terminal sign `P.terminal`.
- `MixedSplitInput.FactorInput.β_sq`: the same for the sign `I.β` of the GL input of a
  factor comparison.
- `MixedAmbientFamily.LocalInputs.keyData_of`: for local inputs `L`, a label `s`, a row
  pair `P` between the positive keys `(J.choice y s).pos.key` and
  `(J.choice x (L.move s)).pos.key`, a key change `Kc` with the sign `P.β` and the principal
  Aubert identity `J.PrincipalAubert` for its twisted member, the key data `L.KeyData s P`
  hold. The condition `P.β ^ 2 = 1` among these data is `RowPair.β_sq`.

Each corollary takes `TerminalSquareStatement` as a hypothesis, at the universes of its
correspondence.
