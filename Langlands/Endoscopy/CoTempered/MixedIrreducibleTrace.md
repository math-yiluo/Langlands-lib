# The twisted character form of the sign of the single mixed block on `GL_N(E)`

This module states Proposition 4.5.1 of Atobe, Gan, Ichino, Kaletha, Mínguez, Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3, cited below as AGIKMS) for the irreducible parameter
`ψ₀ = φ₀ ⊠ S₂` of the single mixed block, in the form in which AGIKMS state it: an
identity of twisted characters. It also states that this form implies
`MixedIrreducibleSignStatement` (module `Langlands.Endoscopy.CoTempered.MixedIrreducibleSign`),
the form of the same proposition through a terminal sign. It defines two statements and
proves neither of them.

## The source

For an irreducible representation `π̃` of `GL_N(E) ⋊ ⟨θ⟩` AGIKMS (§4.1, printed pp. 79–80)
set

`D(π̃) = ∑_{P = θ(P)} (-1)^{dim A_M^θ} Ind_{P̃}^{GL̃_N(E)} (Jac_{P̃} π̃)`,

the sum over the `θ`-stable standard parabolic subgroups `P = MN` of `GL_N(E)`, with
`P̃ = P ⋊ ⟨θ⟩`. For a conjugate-self-dual A-parameter `ψ` with Arthur's extension
`π̃_ψ = π_ψ ⊠ θ_A`, the sign `β(ψ) ∈ {±1}` is defined on p. 80 by

`D(π̃_ψ) =_θ β(ψ) π̃_{ψ̂}`,

where `=_θ` is equality of twisted characters and `ψ̂` exchanges the two copies of
`SL₂(ℂ)`. AGIKMS Proposition 4.5.1 (printed p. 94) reads: *assume Hypothesis 4.4.2; if
`ψ` is irreducible and conjugate-self-dual, then `β(ψ) = (-1)^{r(ψ)}`.* So under its
hypothesis the proposition is the identity of twisted characters
`D(π̃_ψ) =_θ (-1)^{r(ψ)} π̃_{ψ̂}`. Hypothesis 4.4.2 (p. 89) asks for Arthur's endoscopic
character relations for the classical groups involved. The proof twists `ψ` into the
parameters of a classical group `G` (Lemma 4.1.2), uses `A_ψ = {1}` and Lemma 4.4.4 (1)
to reduce `β(ψ)` to `β(π)` for one member `π` of the packet, takes `π` in the associated
L-packet (Arthur, Proposition 7.4.1, and Mok, Proposition 8.4.1), and reads off the sign
from an embedding `π ↪ ρ|·|^{x_1} × ⋯ × ρ|·|^{x_n} ⋊ σ` with `n = [ab/2]` for
`ψ = ρ ⊠ S_a ⊠ S_b` (Theorem C.4.3), where `r(ψ) = [ab/2]`. The proof of
Proposition 4.5.2 (pp. 94–96) applies Proposition 4.5.1 to `ψ₀ = φ₀ ⊠ S₂`.

## `MixedIrreducibleTraceStatement`

The binders are those of `MixedIrreducibleSignStatement`: a `p`-adic field `F`, an
extension `E` with an optional quadratic lift `lift` (`lift = none → E = baseExtension F`),
a family `X` over `Fin 1` of common parity `ε` and positive dimensions `d j` whose block
`X k` has the shape `MixedOperators.Shape (X k)` (`X k = φ₀ ⊠ S₂` with `φ₀` irreducible
and tempered), the pinned twist `σ` (`σ * σ = 1`, continuous for the topology of
`fieldData F E`, `σ = 1 ↔ lift = none`), an additive character `ψW` fixed by `σ`, a full
correspondence `c`, and Arthur rows

- `src : MixedOperators.ArthurRow σ hσ ψW c X`, the representation `π_{ψ₀}` with
  Arthur's action `θ_A`, and
- `tgt : MixedOperators.ArthurRow σ hσ ψW c (fun j => swapRep (X j))`, the representation
  `π_{ψ̂₀}` with Arthur's action.

On `GL_N(E)`, `N = ∑ j, d j`, the statement uses the topology of `fieldData F E` and the
Borel σ-algebra. Its conclusion is: for every proof `hπ` that `tgt.rep.representation` is
admissible, every Haar measure `μ` and every test function `f`,

`(MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists).traceDiagram.alternating μ (N - 1) f
  = MixedCross.sign lift X * twistedDistribution μ tgt.rep.representation hπ tgt.action.toLinearMap f`.

Here `sourceComplex ..` is the actual twisted Aubert complex of `(π_{ψ₀}, θ_A)` with the
pinned twist, and `TraceDiagram.alternating μ (N - 1) f` (module
`Langlands.Endoscopy.TwistedAubert.EulerTrace`) is
`∑_{i ≤ N - 1} (-1)^i Θ_i(f)`, where `Θ_i` is the twisted distribution of the operator of
the complex in degree `i`. Degree `N - 1` is the top degree: degree `i` is indexed by the
sets of `i` cuts of `N` (`Cuts N = Finset (Fin (N - 1))`, module
`Langlands.Endoscopy.TwistedAubert.GLChain`), so a cut set has at most `N - 1` elements.
For a supporting shape `B` the complex vanishes above degree `B.length - 1`
(`GLComplex.vanishes`), so by `TraceDiagram.truncate` the alternating trace through
`N - 1` equals the one through `B.length - 1`, and `GLComplex.trace_cuts` (module
`Langlands.Endoscopy.TwistedAubert.GLTrace`) writes the latter as the sum over the cut
sets stable under the reflection `roots N`, that is the `θ`-stable standard parabolic
subgroups, of the twisted traces of the terms of the complex, with sign `-1` to the number
of reflection orbits of cuts. That number is `dim (A_M/A_{GL_N(E)})^θ`, which AGIKMS (p. 80)
note equals `dim A_M^θ`. This is the Library's form of the twisted character of
`D(π̃_{ψ₀})`, and the statement is
`D(π̃_{ψ₀}) =_θ (-1)^{r(ψ₀)} π̃_{ψ̂₀}`: the scalar `MixedCross.sign lift X` is `-1` to the
number of pairs, under conjugate duality (ordinary duality when `lift = none`), in the
combined multiset of infinitesimal Weil classes of the `X j`, which for
`ψ₀ = ρ ⊠ S_a ⊠ S₂` is `(-1)^{r(ψ₀)}` (see `MixedIrreducibleSign.md`).

The quantifier over `hπ` costs nothing: `tgt.rep` has finite length, so it is admissible
(`glFiniteLengthAdmissibility`), and the twisted distribution does not depend on the proof.

Like `MixedIrreducibleSignStatement`, the statement does not assume Hypothesis 4.4.2. It
records the conclusion of Proposition 4.5.1 for `ψ₀`, and a proof of it has to supply the
classical-group input of AGIKMS's argument or another route.

## `MixedIrreducibleSignTraceReductionStatement`

`MixedIrreducibleSignTraceReductionStatement` is the implication

`MixedIrreducibleTraceStatement → MixedIrreducibleSignStatement`

at the same universe levels. The terminal sign form of `MixedIrreducibleSignStatement`
fixes a supporting block shape `B` and a map from the terminal object of degree
`B.length - 1` to `tgt.rep`, and asks that a lift of one nonzero vector be multiplied by
`(-1)^{B.length - 1} * MixedCross.sign lift X` times `tgt.action`. By
`TraceDiagram.alternating_signed` (module `Langlands.Endoscopy.TwistedAubert.TerminalSign`)
a terminal sign `β` gives the identity of the alternating trace through degree
`B.length - 1` with `β` times the twisted distribution of `tgt.action`. The reduction
compares this with the twisted character form: the complex vanishes above degree
`B.length - 1` (`GLComplex.vanishes`), so the two alternating traces agree, and the twisted
character of the irreducible `tgt.rep` with its invertible operator is not zero, so
`β = MixedCross.sign lift X`. The existence of some terminal sign comes from the ordinary
Aubert swap of the two rows (`MixedOrdinarySwapStatement`, module
`Langlands.Endoscopy.CoTempered.MixedOrdinarySwap`).
