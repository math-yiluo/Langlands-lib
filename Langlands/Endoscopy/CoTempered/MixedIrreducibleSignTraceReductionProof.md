# From the twisted character form to the terminal sign of the single mixed block

This module proves `MixedIrreducibleSignTraceReductionStatement` (module
`Langlands.Endoscopy.CoTempered.MixedIrreducibleTrace`): the twisted character form
`MixedIrreducibleTraceStatement` of Proposition 4.5.1 of Atobe, Gan, Ichino, Kaletha,
Mínguez, Shin (arXiv:2410.13504v3) for `ψ₀ = φ₀ ⊠ S₂`, the identity
`D(π̃_{ψ₀}) =_θ (-1)^{r(ψ₀)} π̃_{ψ̂₀}`, implies its terminal sign form
`MixedIrreducibleSignStatement` (module `Langlands.Endoscopy.CoTempered.MixedIrreducibleSign`).
The theorem is `mixedIrreducibleSignTraceReduction`. The argument is the Library's own
comparison of two trace identities on the irreducible last quotient; AGIKMS use the
twisted character form directly and do not pass through a terminal sign.

## The proof

Fix the data of `MixedIrreducibleSignStatement`: the family `X` over `Fin 1` with
`X k = φ₀ ⊠ S₂`, the pinned twist `σ`, the rows `src` (the representation `π_{ψ₀}` with
Arthur's action) and `tgt` (`π_{ψ̂₀}` with Arthur's action), and write `Z` for the twisted
Aubert complex `MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists`
on `GL_N(E)`, `N = ∑ j, d j`.

1. **Some terminal sign.** `MixedOperators.ArthurRow.exists_terminalSign`, applied to the
   proved `mixedOrdinarySwap` (the ordinary Aubert swap of the two rows), gives a scalar `β`
   and a terminal sign of `Z` on `tgt` with this scalar: a block shape `B` supporting `Z`
   (`Z.Supported B`) and an intertwining map `t` from the object of `Z` in degree
   `m = B.length - 1` to `tgt.rep` such that `Detects m (t ∘ Z.projection m) tgt.action β`,
   that is, some vector `v` with `q v ≠ 0` for `q = t ∘ Z.projection m` satisfies
   `q (op_m v) = ((-1)^m β) • tgt.action (q v)`. The temperedness hypothesis of that lemma,
   for blocks other than `k`, is vacuous on `Fin 1`. The proof keeps `B` and `t` and shows
   that `β = MixedCross.sign lift X`; then the same `B`, `t` and `v` give the conclusion.

2. **The set-up on the last quotient.** With the topology and Borel structure of
   `fieldData F E` on `GL_N(E)`, `tgt.rep` is admissible (`glFiniteLengthAdmissibility`,
   from `tgt.finite`). The map `t` is nonzero, since `q v ≠ 0`, so `Z.resolves_comp`
   (with `src.irreducible` and `tgt.irreducible`) shows that `q` resolves the complex in
   degree `m` (`TraceDiagram.Resolves`): the complex is exact below degree `m`, `q` is
   surjective, and its kernel is the space of boundaries in degree `m`. The
   involution of `Z` is `θ = glTwist σ N hσ`, continuous (`continuous_glTwist`) and
   involutive (`glTwist_involutive`), and `Z.equivariant` gives
   `op_m (ρ_m g w) = ρ_m (θ g) (op_m w)`.

3. **Two trace identities in degree `m`.** For every test function `f` and the Haar measure
   `Measure.haar`:
   - `TraceDiagram.alternating_signed` (module `Langlands.Endoscopy.TwistedAubert.TerminalSign`)
     turns the terminal sign into
     `Z.alternating m f = β * twistedDistribution (tgt.rep) (tgt.action) f`;
   - `MixedIrreducibleTraceStatement` gives the same identity through degree `N - 1` with the
     scalar `MixedCross.sign lift X`. Since `B.length ≤ N`, `m ≤ N - 1`, and `Z` vanishes
     above degree `m` (`GLComplex.vanishes`), so `TraceDiagram.truncate` (module
     `Langlands.Endoscopy.TwistedAubert.GLTrace`) identifies the alternating traces through
     `m` and through `N - 1`. Hence
     `Z.alternating m f = MixedCross.sign lift X * twistedDistribution (tgt.rep) (tgt.action) f`.

4. **The scalars agree.** `Resolves.signedOp_eq_of_trace` (module
   `Langlands.Endoscopy.TwistedAubert.SignedDescent`) says that for an irreducible
   admissible last quotient, a continuous involution and an invertible operator `A`
   intertwining `π` with its `θ`-twist, an Euler trace identity with scalar `c` forces the
   signed action `signedOp` of the complex on the last quotient to equal `c • A`; its proof
   uses Schur's lemma for admissible irreducible representations and the nonvanishing of
   the twisted character. Applied to both identities of step 3 with `A = tgt.action`, it
   gives `β • A = signedOp = MixedCross.sign lift X • A`. Evaluating at `q v`, where
   `A (q v) ≠ 0` because `A` is injective and `q v ≠ 0`, gives
   `β = MixedCross.sign lift X` (`smul_left_injective`).

5. Rewriting the scalar of the `Detects` witness of step 1 by this equality gives the terminal
   sign with scalar `MixedCross.sign lift X` required by `MixedIrreducibleSignStatement`.

## Lean notes

The proof generalizes `sourceComplex ..` to a variable `Z` once the facts that depend on
its definition are collected (`src.irreducible` for its source representation, and that its
involution is `glTwist σ N hσ` by `rfl`); this keeps the later steps from unfolding the
complex.
